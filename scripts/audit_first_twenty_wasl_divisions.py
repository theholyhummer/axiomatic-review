#!/usr/bin/env python3
import argparse,json,re,importlib.util
from copy import deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("div",HERE/"apply_remaining_exhaustive_divisions.py")
div=importlib.util.module_from_spec(spec)
spec.loader.exec_module(div)
W=div.W
FIRST=["-2","-1","0","1","2","3","4","5","6","6.5","7","8","8.5","9","10","11","12","12.4","12.5","13"]
DIG=str.maketrans("٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹","01234567890123456789")
CAPS={"EarlyFitchContinuous","WaslFitchThroughTen","WaslFitchTenToTwenty"}

def num_token(s):
    s=s.translate(DIG).replace("٫",".").replace("،",".")
    m=re.match(r"^\s*الوصل(?:\s*/\s*(?:المبرهنة|المُبرهنة))?\s+(-?\d+(?:\.\d+)?)\s*$",s)
    return m.group(1) if m else None

def conn_tables(root):
    body=root.find(W+"body");cur=None;out=[]
    for ch in list(body):
        if ch.tag==W+"p":
            if div.pstyle(ch).startswith("Heading"):
                n=num_token(div.txt(ch).strip())
                if n is not None:
                    cur=n
            continue
        if cur in FIRST and ch.tag==W+"tbl" and div.cap(ch) in CAPS:
            out.append((cur,ch))
    return out

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("word",type=Path)
    ap.add_argument("--out",type=Path,required=True)
    a=ap.parse_args()
    with ZipFile(a.word) as z:
        root=E.fromstring(z.read("word/document.xml"))
    before=conn_tables(root)
    existing={n:0 for n in FIRST};tables={n:0 for n in FIRST}
    for n,t in before:
        tables[n]+=1
        existing[n]+=sum(1 for x in t.iter(W+"tbl") if div.cap(x)=="ContinuationExhaustiveDivision")
    work=deepcopy(root)
    stripped=div.strip_existing(work)
    targets=conn_tables(work)
    result={"range":"first-20-connections-in-document-order","connections":FIRST,"tables_by_connection":tables,"existing_divisions_by_connection":existing,"all_continuation_divisions_stripped_in_memory":stripped,"candidates":[]}
    for n,t in targets:
        rs=div.rows(t)
        for pi,r in enumerate(rs):
            if r["n"] is None or not div.explicit_candidate(r):
                continue
            st=div.structure(rs,pi)
            item={"connection":n,"caption":div.cap(t),"pid":r["pid"],"step":r["n"],"depth":r["depth"],"text":r["text"],"structure":None}
            if st is not None:
                item["structure"]={"kind":st["kind"],"merge":st["merge"],"branch1_first":rs[st["a"]]["n"],"branch2_first":rs[st["b"]]["n"],"common_step":rs[st["e"]]["n"] if st["e"]<len(rs) else None}
            else:
                item["context"]=[{"step":x["n"],"pid":x["pid"],"depth":x["depth"],"opening":x["opening"],"text":x["text"]} for x in rs[pi:min(len(rs),pi+14)]]
            result["candidates"].append(item)
    result["candidate_count"]=len(result["candidates"])
    result["structured_count"]=sum(x["structure"] is not None for x in result["candidates"])
    result["unstructured_count"]=sum(x["structure"] is None for x in result["candidates"])
    result["structured_by_connection"]={n:sum(x["connection"]==n and x["structure"] is not None for x in result["candidates"]) for n in FIRST}
    result["unstructured_by_connection"]={n:sum(x["connection"]==n and x["structure"] is None for x in result["candidates"]) for n in FIRST}
    a.out.write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({k:v for k,v in result.items() if k!="candidates"},ensure_ascii=False))
if __name__=="__main__":
    main()
