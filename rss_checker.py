#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
rss_checker.py - Global_News_RSS_V2 自动检测程序

对数据库中的每个 Feed 地址发起真实 HTTP 请求, 并记录:
  HTTP 状态 / 最终地址 / Feed 格式(RSS, Atom, RSS1.0/RDF, JSON Feed) / 能否解析出
  标题+链接+发布时间 / 最新文章时间 / 失效类别(404, 403, 需订阅, 超时, DNS 失败, 非 Feed 页面 ...)

只依赖 Python 3.8+ 标准库 (无需安装任何第三方包)。

用法示例:
  python rss_checker.py                                   # 检测同目录下 Global_News_RSS_V2.csv 全部 Feed
  python rss_checker.py --only-unverified                 # 只测尚未验证的
  python rss_checker.py --input checked/Global_News_RSS_V2.checked.csv --retry-failed   # 只重测 403/超时/5xx 等待复检的
  python rss_checker.py --input checked/Global_News_RSS_V2.checked.csv --retry-failed --ua "Mozilla/5.0 ..."  # 换请求头再试
  python rss_checker.py --limit 50 --workers 8            # 先小批量试跑
  python rss_checker.py --country USA --stype 官方         # 只测美国的官方源
  python rss_checker.py --input my_urls.txt               # 也可直接给一个每行一个 URL 的文本文件
  python rss_checker.py --input Global_News_RSS_V2.json --out-dir checked

输出(默认写入 ./checked/):
  Global_News_RSS_V2.checked.csv / .json   更新了 验证时间/HTTP状态/解析状态/最新文章时间/是否启用
  Global_News_RSS_V2.valid.opml            仅包含本次检测通过的 Feed
  check_report.md                          汇总: 有效/失效/待复检数量、按状态与国家统计

注意: 检测结果只代表"运行这次程序时、从你这台机器的网络"看到的情况。
某些站点会按地区/IP 拦截或限流(403/429), 请在不同网络下复测后再判定为失效。
"""
import argparse
import collections
import csv
import datetime as dt
import email.utils
import gzip
import io
import json
import os
import re
import socket
import ssl
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
import zlib
from concurrent.futures import ThreadPoolExecutor, as_completed

UA = ("Mozilla/5.0 (compatible; GlobalNewsRSS-Checker/2.0; +https://example.invalid/rss-checker) "
      "Feed-Validator")
ACCEPT = "application/rss+xml, application/atom+xml, application/feed+json, application/json, application/xml;q=0.9, text/xml;q=0.9, */*;q=0.5"
MAX_BYTES = 3 * 1024 * 1024

# 机器可读的状态码(写入 解析状态 列); 前缀决定是否"有效"
OK = "有效"
# 这些状态属于"可能是临时/拦截造成, 需换网络或稍后复测", 与 check_one 里 retry=True 的状态一一对应
RETRY_PREFIXES = ("403禁止访问", "限流", "服务器错误", "超时", "域名解析失败", "连接失败", "SSL/证书错误")
CATEGORIES = {
    "有效": "OK",
}


# ----------------------------------------------------------------------------- fetching
class Result(dict):
    pass


def _decode(body, headers):
    enc = (headers.get("Content-Encoding") or "").lower()
    try:
        if enc == "gzip":
            body = gzip.decompress(body)
        elif enc == "deflate":
            try:
                body = zlib.decompress(body)
            except zlib.error:
                body = zlib.decompress(body, -zlib.MAX_WBITS)
    except Exception:
        pass
    return body


class NoRedirectLimit(urllib.request.HTTPRedirectHandler):
    max_redirections = 8


def fetch(url, timeout):
    """Return (http_status, final_url, body_bytes, content_type, error_str)."""
    ctx = ssl.create_default_context()
    opener = urllib.request.build_opener(NoRedirectLimit(), urllib.request.HTTPSHandler(context=ctx))
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": ACCEPT, "Accept-Encoding": "gzip, deflate"})
    try:
        with opener.open(req, timeout=timeout) as r:
            body = r.read(MAX_BYTES + 1)[:MAX_BYTES]
            return r.status, r.geturl(), _decode(body, r.headers), r.headers.get("Content-Type", ""), ""
    except urllib.error.HTTPError as e:
        try:
            body = _decode(e.read(200000), e.headers)
        except Exception:
            body = b""
        return e.code, e.geturl() or url, body, e.headers.get("Content-Type", "") if e.headers else "", ""
    except urllib.error.URLError as e:
        reason = e.reason
        if isinstance(reason, socket.timeout) or "timed out" in str(reason):
            return 0, url, b"", "", "timeout"
        if isinstance(reason, socket.gaierror):
            return 0, url, b"", "", "dns"
        if isinstance(reason, ssl.SSLError) or "CERTIFICATE" in str(reason).upper():
            return 0, url, b"", "", "ssl"
        return 0, url, b"", "", "connect:" + str(reason)[:80]
    except socket.timeout:
        return 0, url, b"", "", "timeout"
    except (ConnectionError, OSError) as e:
        return 0, url, b"", "", "connect:" + str(e)[:80]
    except Exception as e:  # noqa
        return 0, url, b"", "", "error:" + str(e)[:80]


# ----------------------------------------------------------------------------- parsing
DATE_FORMATS = ["%Y-%m-%dT%H:%M:%S%z", "%Y-%m-%dT%H:%M:%S.%f%z", "%Y-%m-%d %H:%M:%S%z", "%Y-%m-%dT%H:%M:%S", "%Y-%m-%d %H:%M:%S",
                "%Y-%m-%d", "%a, %d %b %Y %H:%M:%S %z", "%a, %d %b %Y %H:%M:%S %Z", "%d %b %Y %H:%M:%S %z"]


def parse_date(s):
    if not s:
        return None
    s = s.strip()
    try:
        d = email.utils.parsedate_to_datetime(s)
        if d:
            return d if d.tzinfo else d.replace(tzinfo=dt.timezone.utc)
    except Exception:
        pass
    s2 = re.sub(r"Z$", "+0000", s)
    s2 = re.sub(r"([+-]\d\d):(\d\d)$", r"\1\2", s2)
    for f in DATE_FORMATS:
        try:
            d = dt.datetime.strptime(s2, f)
            return d if d.tzinfo else d.replace(tzinfo=dt.timezone.utc)
        except ValueError:
            continue
    return None


def local(tag):
    return tag.rsplit("}", 1)[-1] if isinstance(tag, str) else ""


def child_text(el, *names):
    for c in el:
        if local(c.tag) in names and (c.text or "").strip():
            return c.text.strip()
    return ""


def sniff_xml(body):
    """Strip BOM and leading whitespace; return str-decodable bytes."""
    if body.startswith(b"\xef\xbb\xbf"):
        body = body[3:]
    return body.lstrip()


def parse_feed(body):
    """Return dict(format, entries, with_title, with_link, with_date, latest, titles) or raise ValueError(reason)."""
    b = sniff_xml(body)
    if not b:
        raise ValueError("empty")
    head = b[:400].lower()
    # JSON Feed
    if head.startswith(b"{"):
        try:
            j = json.loads(b.decode("utf-8", "replace"))
        except Exception:
            raise ValueError("not_feed:bad_json")
        if "jsonfeed.org" in str(j.get("version", "")) or "items" in j:
            items = j.get("items") or []
            out = _summ("JSON Feed", [(i.get("title") or i.get("summary") or "", i.get("url") or i.get("external_url") or "",
                                       i.get("date_published") or i.get("date_modified") or "") for i in items])
            return out
        raise ValueError("not_feed:json_not_feed")
    if head.startswith(b"<!doctype html") or b"<html" in head:
        raise ValueError("not_feed:html")
    try:
        root = ET.fromstring(b)
    except ET.ParseError:
        # lenient retry: drop invalid control chars and undeclared entities
        txt = b.decode("utf-8", "replace")
        txt = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", txt)
        txt = re.sub(r"&(?!(amp|lt|gt|quot|apos|#\d+|#x[0-9a-fA-F]+);)", "&amp;", txt)
        txt = re.sub(r"^<\?xml[^>]*\?>", "", txt.lstrip())
        try:
            root = ET.fromstring(txt)
        except ET.ParseError as e:
            if re.search(r"<html", txt[:1000], re.I):
                raise ValueError("not_feed:html")
            raise ValueError("parse_error:" + str(e)[:60])
    r = local(root.tag).lower()
    rows = []
    if r == "rss":
        ch = next((c for c in root if local(c.tag) == "channel"), root)
        for it in ch:
            if local(it.tag) == "item":
                rows.append((child_text(it, "title"), child_text(it, "link") or child_text(it, "guid"),
                             child_text(it, "pubDate", "date", "updated")))
        return _summ("RSS", rows, "RSS " + (root.get("version") or "2.0"))
    if r == "rdf":
        for it in root:
            if local(it.tag) == "item":
                rows.append((child_text(it, "title"), child_text(it, "link"), child_text(it, "date", "pubDate")))
        return _summ("RSS", rows, "RSS 1.0 (RDF)")
    if r == "feed":
        for it in root:
            if local(it.tag) == "entry":
                link = ""
                for l in it:
                    if local(l.tag) == "link":
                        if l.get("rel") in (None, "alternate") and l.get("href"):
                            link = l.get("href")
                            break
                        link = link or l.get("href") or ""
                rows.append((child_text(it, "title"), link, child_text(it, "published", "updated", "created")))
        return _summ("Atom", rows, "Atom")
    raise ValueError("not_feed:xml_root_" + r[:20])


def _summ(fmt, rows, label=None):
    dates = [parse_date(d) for _, _, d in rows]
    dd = [d for d in dates if d]
    return {
        "format": fmt, "label": label or fmt, "entries": len(rows),
        "with_title": sum(1 for t, _, _ in rows if t.strip()),
        "with_link": sum(1 for _, l, _ in rows if l.strip()),
        "with_date": len(dd),
        "latest": max(dd).astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ") if dd else "",
        "titles": [t.strip()[:80] for t, _, _ in rows[:3]],
    }


AUTODISCOVER = re.compile(r'<link[^>]+type=["\']application/(?:rss|atom)\+xml["\'][^>]*>', re.I)


def discover_links(body, base):
    out = []
    try:
        txt = body[:300000].decode("utf-8", "replace")
    except Exception:
        return out
    for m in AUTODISCOVER.finditer(txt):
        h = re.search(r'href=["\']([^"\']+)["\']', m.group(0), re.I)
        if h:
            out.append(urllib.parse.urljoin(base, h.group(1)))
    return out[:5]


# ----------------------------------------------------------------------------- classification
def check_one(url, timeout, retries):
    res = Result(url=url, checked_at=dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"), http="", final_url="",
                 state="", detail="", format="", entries=0, latest="", ok=False, retry=False, autodiscovered="")
    status, final, body, ctype, err = 0, url, b"", "", ""
    for attempt in range(retries + 1):
        status, final, body, ctype, err = fetch(url, timeout)
        transient = err in ("timeout",) or err.startswith("connect:") or status in (0, 429, 500, 502, 503, 504)
        if not transient:
            break
        time.sleep(1.5 * (attempt + 1))
    res["http"] = status if status else ""
    res["final_url"] = final if final != url else ""
    if err:
        res["state"] = {"timeout": "超时", "dns": "域名解析失败", "ssl": "SSL/证书错误"}.get(err, "连接失败")
        res["detail"] = err
        res["retry"] = True
        return res
    if status in (401, 402, 407):
        res["state"], res["detail"] = "需订阅/授权(%d)" % status, "需要登录、付费或代理认证"
        return res
    if status == 403:
        res["state"], res["detail"], res["retry"] = "403禁止访问", "站点拒绝本次请求(可能是地区/IP/UA 拦截, 建议换网络复测)", True
        return res
    if status in (404, 410):
        res["state"], res["detail"] = "失效(%d)" % status, "地址不存在/已下线"
        return res
    if status == 429:
        res["state"], res["detail"], res["retry"] = "限流(429)", "请求过于频繁, 稍后复测", True
        return res
    if status >= 500:
        res["state"], res["detail"], res["retry"] = "服务器错误(%d)" % status, "", True
        return res
    if status >= 400 or status == 0:
        res["state"], res["detail"] = "HTTP错误(%s)" % status, ""
        return res
    try:
        p = parse_feed(body)
    except ValueError as e:
        reason = str(e)
        if reason.startswith("not_feed:html"):
            res["state"] = "非Feed页面(HTML)"
            found = discover_links(body, final)
            res["autodiscovered"] = " | ".join(found)
            res["detail"] = "返回HTML页面, 很可能是目录页/订阅说明页" + ("; 页面声明的Feed: " + found[0] if found else "")
        elif reason == "empty":
            res["state"], res["detail"] = "空响应", ""
        else:
            res["state"], res["detail"] = "无法解析", reason
        return res
    res["format"] = p["label"]
    res["entries"] = p["entries"]
    res["latest"] = p["latest"]
    if p["entries"] == 0:
        res["state"], res["detail"] = "有效但无文章", "Feed 结构正确但当前条目数为 0"
        res["ok"] = True
        return res
    miss = []
    if not p["with_title"]:
        miss.append("无标题")
    if not p["with_link"]:
        miss.append("无链接")
    if not p["with_date"]:
        miss.append("无发布时间")
    res["ok"] = bool(p["with_title"] and p["with_link"])
    if res["ok"]:
        res["state"] = OK if not miss else "有效(缺字段:" + "/".join(miss) + ")"
        res["detail"] = "%d 条; 示例: %s" % (p["entries"], " / ".join(p["titles"][:2]))
    else:
        res["state"] = "解析不完整(" + "/".join(miss) + ")"
    return res


# ----------------------------------------------------------------------------- IO
FIELD_URL = ("RSS地址", "url", "URL", "feed_url", "xmlUrl")


def load_input(path):
    ext = os.path.splitext(path)[1].lower()
    if ext == ".csv":
        with open(path, encoding="utf-8-sig", newline="") as f:
            return list(csv.DictReader(f))
    if ext == ".json":
        j = json.load(open(path, encoding="utf-8"))
        return j["feeds"] if isinstance(j, dict) and "feeds" in j else j
    if ext in (".opml", ".xml"):
        rows = []
        t = open(path, encoding="utf-8", errors="replace").read()
        for m in re.finditer(r"<outline[^>]*xmlUrl=\"([^\"]+)\"[^>]*>", t):
            nm = re.search(r'(?:title|text)="([^"]*)"', m.group(0))
            rows.append({"RSS地址": m.group(1), "RSS名称": nm.group(1) if nm else ""})
        return rows
    # plain text: one URL per line
    return [{"RSS地址": l.strip()} for l in open(path, encoding="utf-8") if l.strip().startswith("http")]


def url_of(row):
    for k in FIELD_URL:
        if row.get(k):
            return row[k].strip()
    return ""


def main():
    ap = argparse.ArgumentParser(description="Global_News_RSS_V2 检测程序")
    ap.add_argument("--input", default="Global_News_RSS_V2.csv")
    ap.add_argument("--out-dir", default="checked")
    ap.add_argument("--workers", type=int, default=24, help="总并发数")
    ap.add_argument("--per-host", type=int, default=2, help="同一域名的最大并发(礼貌访问)")
    ap.add_argument("--timeout", type=float, default=15)
    ap.add_argument("--retries", type=int, default=1)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--only-unverified", action="store_true", help="跳过已有 验证时间 的记录")
    ap.add_argument("--country", help="按国家代码过滤, 如 USA")
    ap.add_argument("--stype", help="按来源类型关键字过滤, 如 官方")
    ap.add_argument("--retry-failed", action="store_true",
                    help="只重测上次结果为 403/限流/5xx/超时/DNS失败/连接失败/SSL错误 的记录(输入应为 checked 目录里的 .checked.csv)")
    ap.add_argument("--ua", default="", help="自定义 User-Agent。默认使用本程序的标识; 部分站点会拦截陌生 UA, 可改成常见浏览器 UA 再试")
    args = ap.parse_args()
    global UA
    if args.ua:
        UA = args.ua

    rows = load_input(args.input)
    todo = []
    for r in rows:
        u = url_of(r)
        if not u:
            continue
        if r.get("记录类型") and r["记录类型"] != "Feed":
            continue
        if args.retry_failed:
            if not (r.get("解析状态") or "").startswith(RETRY_PREFIXES):
                continue
        elif args.only_unverified and r.get("验证时间"):
            continue
        if args.country and r.get("国家代码") != args.country:
            continue
        if args.stype and args.stype not in (r.get("来源类型") or ""):
            continue
        todo.append(r)
    if args.limit:
        todo = todo[:args.limit]
    print("待检测 %d 个 Feed (共读取 %d 行)" % (len(todo), len(rows)), flush=True)

    host_sem = collections.defaultdict(lambda: threading.Semaphore(args.per_host))
    lock = threading.Lock()

    def work(r):
        u = url_of(r)
        h = urllib.parse.urlsplit(u).netloc.lower()
        with lock:
            sem = host_sem[h]
        with sem:
            return r, check_one(u, args.timeout, args.retries)

    done = 0
    results = {}
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(work, r) for r in todo]
        for f in as_completed(futs):
            r, res = f.result()
            results[url_of(r)] = res
            done += 1
            if done % 25 == 0 or done == len(todo):
                print("  %d/%d  (%.0fs)" % (done, len(todo), time.time() - t0), flush=True)

    # apply results to rows
    for r in rows:
        res = results.get(url_of(r))
        if not res:
            continue
        r["验证时间"] = res["checked_at"]
        r["HTTP状态"] = str(res["http"])
        r["解析状态"] = res["state"] + (" | " + res["detail"] if res["detail"] and not res["ok"] else "")
        r["最新文章时间"] = res["latest"]
        if res["format"]:
            r["Feed格式"] = res["format"]
            r["格式依据"] = "已解析"
        if res["ok"]:
            r["是否启用"] = "True"
        elif not res["retry"]:
            r["是否启用"] = "False"
        # retry-type failures (timeout/403/429/5xx) keep their previous 是否启用 value: 需换网络复测
        r["最终地址"] = res["final_url"]
        r["页面声明的Feed"] = res["autodiscovered"]

    os.makedirs(args.out_dir, exist_ok=True)
    base = os.path.splitext(os.path.basename(args.input))[0]
    if base.endswith(".checked"):  # 对 checked 文件重测时沿用原文件名, 避免出现 .checked.checked
        base = base[:-len(".checked")]
    if rows:
        keys = list(rows[0].keys())
        for extra in ("最终地址", "页面声明的Feed"):
            if extra not in keys:
                keys.append(extra)
        with open(os.path.join(args.out_dir, base + ".checked.csv"), "w", encoding="utf-8-sig", newline="") as f:
            w = csv.DictWriter(f, fieldnames=keys, extrasaction="ignore")
            w.writeheader()
            w.writerows(rows)
        with open(os.path.join(args.out_dir, base + ".checked.json"), "w", encoding="utf-8") as f:
            json.dump({"checked_at": dt.datetime.now(dt.timezone.utc).isoformat(), "feeds": rows}, f, ensure_ascii=False, indent=1)

    # opml of valid feeds
    def esc(s):
        return (s or "").replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;")
    # 有效 OPML 包含全库当前所有有效记录(含以前检测通过的), 重测不会丢失旧结果
    valid = [(r, {"format": r.get("Feed格式", "")}) for r in rows
             if url_of(r) and (r.get("解析状态") or "").startswith("有效") and (not r.get("记录类型") or r.get("记录类型") == "Feed")]
    by_cc = collections.defaultdict(list)
    for r, res in valid:
        by_cc[(r.get("国家名称") or "未标注国家")].append((r, res))
    with open(os.path.join(args.out_dir, base + ".valid.opml"), "w", encoding="utf-8") as f:
        f.write('<?xml version="1.0" encoding="UTF-8"?>\n<opml version="2.0">\n<head><title>Global News RSS V2 - verified valid</title></head>\n<body>\n')
        for cn in sorted(by_cc):
            f.write('<outline text="%s" title="%s">\n' % (esc(cn), esc(cn)))
            for r, res in by_cc[cn]:
                nm = r.get("RSS名称") or url_of(r)
                typ = "atom" if "Atom" in res["format"] else "rss"
                f.write('  <outline type="%s" text="%s" title="%s" xmlUrl="%s"/>\n' % (typ, esc(nm), esc(nm), esc(url_of(r))))
            f.write("</outline>\n")
        f.write("</body>\n</opml>\n")

    # report
    cnt = collections.Counter(("有效" if res["ok"] else res["state"].split("(")[0]) for res in results.values())
    with open(os.path.join(args.out_dir, "check_report.md"), "w", encoding="utf-8") as f:
        f.write("# 检测报告\n\n- 检测时间(UTC): %s\n- 检测数量: %d\n- 有效: %d\n- 需复检(超时/403/429/5xx/连接失败): %d\n- 失效或非Feed: %d\n\n"
                % (dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M"), len(results), sum(r["ok"] for r in results.values()),
                   sum((not r["ok"]) and r["retry"] for r in results.values()), sum((not r["ok"]) and not r["retry"] for r in results.values())))
        f.write("## 本次检测按状态\n\n| 状态 | 数量 |\n|---|---:|\n")
        for k, v in cnt.most_common():
            f.write("| %s | %d |\n" % (k, v))
        allc = collections.Counter()
        for r in rows:
            if not url_of(r) or (r.get("记录类型") and r.get("记录类型") != "Feed"):
                continue
            s = (r.get("解析状态") or "")
            allc["有效" if s.startswith("有效") else ("待复检" if s.startswith(RETRY_PREFIXES) else ("未验证" if not r.get("验证时间") else "失效或非Feed"))] += 1
        f.write("\n## 全库当前状态\n\n| 状态 | 数量 |\n|---|---:|\n")
        for k, v in allc.most_common():
            f.write("| %s | %d |\n" % (k, v))
    print("\n完成。 有效 %d / 检测 %d。 输出目录: %s" % (sum(r["ok"] for r in results.values()), len(results), os.path.abspath(args.out_dir)))
    for k, v in cnt.most_common():
        print("  %-18s %d" % (k, v))


if __name__ == "__main__":
    main()
