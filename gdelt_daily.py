#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
gdelt_daily.py - 全球缉毒新闻每日抓取、去重、日报生成（只用免费来源，仅标准库，Python 3.8+）

数据源:
  1) GDELT DOC 2.0 API   (免费, 无需 key)   覆盖全球多语言媒体
  2) Google News 关键词 RSS (免费, 无需 key)  补充本地媒体, 用 --google-news 开启

流程: 按语言构造查询 -> 抓取 -> 噪音过滤 -> URL/标题去重(同语言内聚类) -> 与历史对比只保留新增 -> 输出 CSV/JSON/Markdown 日报

用法:
  python gdelt_daily.py                          # 抓过去 24 小时, 仅 GDELT
  python gdelt_daily.py --google-news            # 同时抓 Google News RSS
  python gdelt_daily.py --langs en,es,zh         # 只抓部分语言
  python gdelt_daily.py --timespan 3d            # 首次运行可回溯 3 天(GDELT 支持 15min/1h/24h/3d/1w 等写法)
  python gdelt_daily.py --all                    # 忽略历史, 输出本次全部结果

输出: ./output/YYYY-MM-DD/{articles.csv, articles.json, report.md}，历史状态保存在 ./output/state.json

重要限制(请阅读):
  * GDELT 要求大约每 5 秒最多 1 次请求, 本程序默认间隔 5.5 秒, 全部语言约需 10-15 分钟。
  * GDELT 单次最多返回 250 条; 某语言某天结果超过 250 条时会被截断(日报"覆盖情况"会提示)。
  * 去重只在同一语言内进行; 不同语言报道同一案件不会合并。
  * 噪音过滤是关键词规则, 会有误杀和漏网, 请按实际结果调整 keywords.json 的 exclude_title_patterns。
  * 本程序抓到的是"新闻线索"(标题/链接/来源/时间), 不是核实过的事实。
"""
import argparse
import csv
import datetime as dt
import html
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict

UA = "Mozilla/5.0 (compatible; DrugNewsMonitor/1.0)"
GDELT_BASE = "https://api.gdeltproject.org/api/v2/doc/doc"
GNEWS_BASE = "https://news.google.com/rss/search"
TRACKING = re.compile(r"^(utm_|fbclid|gclid|mc_cid|mc_eid|ref$|ref_|cmpid|ocid|ito$|smid|source$)", re.I)


# ------------------------------------------------------------------ http
def http_get(url, timeout=30):
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "*/*"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.status, r.read()


def get_with_retry(url, retries=3, base_sleep=6.0, timeout=30):
    """返回 (body_bytes or None, error_str)。对 429/5xx/超时重试。"""
    err = ""
    for i in range(retries + 1):
        try:
            status, body = http_get(url, timeout)
            txt = body[:200].decode("utf-8", "replace").lower()
            if "limit requests" in txt or "one every 5 seconds" in txt:
                err = "被限流(请求过快)"
            else:
                return body, ""
        except urllib.error.HTTPError as e:
            err = "HTTP %d" % e.code
            if e.code not in (429, 500, 502, 503, 504):
                return None, err
        except Exception as e:  # noqa
            err = "%s: %s" % (type(e).__name__, str(e)[:80])
        time.sleep(base_sleep * (i + 1))
    return None, err


# ------------------------------------------------------------------ normalize / dedupe
def norm_url(u):
    try:
        p = urllib.parse.urlsplit(u.strip())
    except Exception:
        return u
    host = p.netloc.lower()
    host = host[4:] if host.startswith("www.") else host
    q = [(k, v) for k, v in urllib.parse.parse_qsl(p.query, keep_blank_values=True) if not TRACKING.match(k)]
    q.sort()
    path = p.path.rstrip("/") or "/"
    return host + path + (("?" + urllib.parse.urlencode(q)) if q else "")


def clean_title(t, source=""):
    t = html.unescape(t or "").strip()
    if source and t.endswith(" - " + source):
        t = t[: -len(source) - 3]
    return re.sub(r"\s+", " ", t)


def title_key(t):
    t = re.sub(r"[\W_]+", " ", t.lower(), flags=re.UNICODE).strip()
    return t


def grams(t):
    s = title_key(t).replace(" ", "")
    if len(s) < 3:
        return {s} if s else set()
    return {s[i:i + 3] for i in range(len(s) - 2)}


def jaccard(a, b):
    if not a or not b:
        return 0.0
    inter = len(a & b)
    return inter / float(len(a) + len(b) - inter)


def cluster(items, thr):
    """同语言内按标题相似度聚类。返回 [cluster], cluster = {'lead': item, 'members': [item,...]}。
    先按 URL 精确合并, 再按标题字符三元组 Jaccard >= thr 合并。"""
    by_url = {}
    for it in items:
        k = norm_url(it["url"])
        if k in by_url:
            by_url[k]["dupe_urls"] += 1
            continue
        it["dupe_urls"] = 0
        by_url[k] = it
    uniq = sorted(by_url.values(), key=lambda x: x["seen"])
    clusters = []
    for it in uniq:
        g = grams(it["title"])
        it["_g"] = g
        placed = False
        for c in clusters:
            if c["lead"]["lang"] != it["lang"]:
                continue
            lg = c["lead"]["_g"]
            if min(len(g), len(lg)) and (min(len(g), len(lg)) / float(max(len(g), len(lg)))) < 0.5:
                continue
            if jaccard(g, lg) >= thr:
                c["members"].append(it)
                placed = True
                break
        if not placed:
            clusters.append({"lead": it, "members": [it]})
    return clusters


# ------------------------------------------------------------------ sources
def parse_gdelt_date(s):
    try:
        return dt.datetime.strptime(s, "%Y%m%dT%H%M%SZ").replace(tzinfo=dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    except Exception:
        return s or ""


def fetch_gdelt(lang_code, cfg, base, timespan, maxrecords):
    q = "(" + " OR ".join(cfg["terms"]) + ") sourcelang:" + cfg["gdelt_lang"]
    params = {"query": q, "mode": "artlist", "format": "json", "maxrecords": str(maxrecords), "timespan": timespan, "sort": "datedesc"}
    url = base + "?" + urllib.parse.urlencode(params)
    body, err = get_with_retry(url)
    info = {"source": "GDELT", "lang": lang_code, "query_terms": len(cfg["terms"]), "fetched": 0, "error": err, "truncated": False}
    if body is None:
        return [], info
    txt = body.decode("utf-8", "replace").strip()
    if not txt:
        return [], info  # 空响应 = 没有结果
    try:
        j = json.loads(txt)
    except ValueError:
        info["error"] = "返回非JSON: " + txt[:100].replace("\n", " ")
        return [], info
    arts = j.get("articles") or []
    out = []
    for a in arts:
        if not a.get("url"):
            continue
        out.append({"source_api": "GDELT", "lang": lang_code, "title": clean_title(a.get("title", "")), "url": a["url"],
                    "domain": a.get("domain", ""), "country": a.get("sourcecountry", ""), "seen": parse_gdelt_date(a.get("seendate", ""))})
    info["fetched"] = len(out)
    info["truncated"] = len(out) >= maxrecords
    return out, info


def fetch_gnews(lang_code, cfg, base, days):
    infos, out = [], []
    q = "(" + " OR ".join(cfg["terms"]) + ") when:%dd" % days
    for hl, gl, ceid in cfg.get("gnews", []):
        url = base + "?" + urllib.parse.urlencode({"q": q, "hl": hl, "gl": gl, "ceid": ceid})
        body, err = get_with_retry(url)
        info = {"source": "GoogleNews:" + gl, "lang": lang_code, "query_terms": len(cfg["terms"]), "fetched": 0, "error": err, "truncated": False}
        if body is not None:
            try:
                root = ET.fromstring(body)
                n = 0
                for it in root.iter("item"):
                    srcel = it.find("source")
                    src = (srcel.text or "").strip() if srcel is not None else ""
                    link = (it.findtext("link") or "").strip()
                    if not link:
                        continue
                    pub = it.findtext("pubDate") or ""
                    try:
                        import email.utils
                        pub = email.utils.parsedate_to_datetime(pub).astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
                    except Exception:
                        pass
                    out.append({"source_api": "GoogleNews", "lang": lang_code, "title": clean_title(it.findtext("title") or "", src), "url": link,
                                "domain": urllib.parse.urlsplit(srcel.get("url")).netloc if srcel is not None and srcel.get("url") else src,
                                "country": gl, "seen": pub})
                    n += 1
                info["fetched"] = n
            except ET.ParseError as e:
                info["error"] = "RSS解析失败: " + str(e)[:60]
        infos.append(info)
        time.sleep(1.5)
    return out, infos


# ------------------------------------------------------------------ filtering / state
def make_excluder(patterns):
    if not patterns:
        return lambda t: False
    rx = re.compile("|".join(re.escape(p) for p in patterns), re.I)
    return lambda t: bool(rx.search(t or ""))


def load_state(path):
    try:
        return json.load(open(path, encoding="utf-8"))
    except Exception:
        return {"seen": {}}


def item_keys(it):
    return ["u:" + norm_url(it["url"]), "t:%s:%s" % (it["lang"], title_key(it["title"])[:120])]


# ------------------------------------------------------------------ report
def write_outputs(outdir, date, clusters, infos, excluded_n, state_skipped, args):
    os.makedirs(outdir, exist_ok=True)
    rows = []
    for ci, c in enumerate(sorted(clusters, key=lambda c: (-len(c["members"]), c["lead"]["seen"])), 1):
        for m in c["members"]:
            rows.append({"cluster": ci, "cluster_size": len(c["members"]), "is_lead": m is c["lead"], "lang": m["lang"], "country": m["country"],
                         "domain": m["domain"], "seen_utc": m["seen"], "title": m["title"], "url": m["url"], "via": m["source_api"]})
    cols = ["cluster", "cluster_size", "is_lead", "lang", "country", "domain", "seen_utc", "title", "url", "via"]
    with open(os.path.join(outdir, "articles.csv"), "w", encoding="utf-8-sig", newline="") as f:
        w = csv.DictWriter(f, fieldnames=cols)
        w.writeheader()
        w.writerows(rows)
    json.dump({"date": date, "clusters": [{"size": len(c["members"]), "lead": {k: c["lead"][k] for k in ("title", "url", "domain", "country", "lang", "seen")},
                                           "members": [{k: m[k] for k in ("title", "url", "domain", "country", "lang", "seen")} for m in c["members"]]} for c in clusters],
               "coverage": infos}, open(os.path.join(outdir, "articles.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)

    n_art = sum(len(c["members"]) for c in clusters)
    L = ["# 全球缉毒新闻线索日报 %s" % date, "",
         "- 新增事件簇 **%d** 个（含 %d 篇文章）；噪音过滤剔除 %d 篇；此前已出现过而跳过 %d 篇" % (len(clusters), n_art, excluded_n, state_skipped),
         "- 抓取窗口：%s；来源：GDELT%s" % (args.timespan, " + Google News" if args.google_news else ""),
         "- 说明：以下为新闻线索，未经核实；去重只在同语言内进行；\"N 家报道\"表示同一标题相近的报道数。", ""]
    by_lang = defaultdict(list)
    for c in clusters:
        by_lang[c["lead"]["lang"]].append(c)
    for lang in sorted(by_lang, key=lambda l: -len(by_lang[l])):
        L.append("## %s（%d 个事件）" % (lang, len(by_lang[lang])))
        L.append("")
        for c in sorted(by_lang[lang], key=lambda c: (-len(c["members"]), c["lead"]["seen"])):
            ld = c["lead"]
            extra = "（%d 家报道）" % len(c["members"]) if len(c["members"]) > 1 else ""
            L.append("- [%s](%s) — %s · %s · %s%s" % (ld["title"].replace("[", "(").replace("]", ")") or ld["url"], ld["url"], ld["domain"], ld["country"], ld["seen"][:16], extra))
        L.append("")
    L.append("## 覆盖情况（抓取是否完整）")
    L.append("")
    L.append("| 来源 | 语言 | 抓到 | 状态 |")
    L.append("|---|---|---:|---|")
    for i in infos:
        st = i["error"] or ("可能被截断(达到上限), 结果不完整" if i["truncated"] else "正常")
        L.append("| %s | %s | %d | %s |" % (i["source"], i["lang"], i["fetched"], st))
    open(os.path.join(outdir, "report.md"), "w", encoding="utf-8").write("\n".join(L) + "\n")
    return len(rows)


# ------------------------------------------------------------------ main
def main():
    ap = argparse.ArgumentParser(description="全球缉毒新闻每日抓取(免费来源)")
    ap.add_argument("--keywords", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "keywords.json"))
    ap.add_argument("--out", default="output")
    ap.add_argument("--langs", default="", help="逗号分隔, 如 en,es,zh; 默认全部")
    ap.add_argument("--timespan", default="24h", help="GDELT timespan, 如 24h / 3d / 1w")
    ap.add_argument("--maxrecords", type=int, default=250)
    ap.add_argument("--google-news", action="store_true")
    ap.add_argument("--sleep", type=float, default=5.5, help="GDELT 请求间隔秒数(官方要求约5秒)")
    ap.add_argument("--sim", type=float, default=0.6, help="标题相似度阈值(0-1), 越高越严格")
    ap.add_argument("--all", action="store_true", help="忽略历史状态, 输出全部")
    ap.add_argument("--gdelt-base", default=GDELT_BASE)
    ap.add_argument("--gnews-base", default=GNEWS_BASE)
    ap.add_argument("--today", default="", help="覆盖日期 YYYY-MM-DD(测试用)")
    args = ap.parse_args()

    cfg = json.load(open(args.keywords, encoding="utf-8"))
    langs = [l for l in (args.langs.split(",") if args.langs else cfg["languages"].keys()) if l in cfg["languages"]]
    if not langs:
        sys.exit("没有可用语言")
    today = args.today or dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d")
    m = re.match(r"^(\d+)([hdw])", args.timespan)
    days = max(1, {"h": lambda n: (n + 23) // 24, "d": lambda n: n, "w": lambda n: n * 7}[m.group(2)](int(m.group(1)))) if m else 1

    all_items, infos = [], []
    for n, lc in enumerate(langs):
        print("[%d/%d] GDELT %s ..." % (n + 1, len(langs), lc), flush=True)
        items, info = fetch_gdelt(lc, cfg["languages"][lc], args.gdelt_base, args.timespan, args.maxrecords)
        all_items += items
        infos.append(info)
        print("      %d 篇 %s" % (info["fetched"], ("错误: " + info["error"]) if info["error"] else ""), flush=True)
        if args.google_news:
            gitems, ginfos = fetch_gnews(lc, cfg["languages"][lc], args.gnews_base, days)
            all_items += gitems
            infos += ginfos
        if n < len(langs) - 1:
            time.sleep(args.sleep)

    excl = make_excluder(cfg.get("exclude_title_patterns", []))
    kept = [i for i in all_items if i["title"] and not excl(i["title"])]
    excluded_n = len(all_items) - len(kept)

    state_path = os.path.join(args.out, "state.json")
    state = load_state(state_path)
    seen = state.get("seen", {})
    fresh, skipped = [], 0
    for it in kept:
        if not args.all and any(k in seen for k in item_keys(it)):
            skipped += 1
            continue
        fresh.append(it)
    clusters = cluster(fresh, args.sim)

    outdir = os.path.join(args.out, today)
    nrows = write_outputs(outdir, today, clusters, infos, excluded_n, skipped, args)

    cutoff = (dt.datetime.strptime(today, "%Y-%m-%d") - dt.timedelta(days=30)).strftime("%Y-%m-%d")
    for c in clusters:
        for mbr in c["members"]:
            for k in item_keys(mbr):
                seen[k] = today
    state["seen"] = {k: v for k, v in seen.items() if v >= cutoff}
    os.makedirs(args.out, exist_ok=True)
    json.dump(state, open(state_path, "w", encoding="utf-8"), ensure_ascii=False)

    errs = [i for i in infos if i["error"]]
    print("\n完成: 抓取 %d 篇, 过滤噪音 %d, 历史已见 %d, 新增 %d 个事件簇 / %d 篇" % (len(all_items), excluded_n, skipped, len(clusters), nrows))
    print("日报: %s" % os.path.join(outdir, "report.md"))
    if errs:
        print("有 %d 个请求失败(见日报覆盖情况), 对应语言/来源本次可能不完整" % len(errs))


if __name__ == "__main__":
    main()
