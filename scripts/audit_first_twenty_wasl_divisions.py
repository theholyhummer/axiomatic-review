#!/usr/bin/env python3
import argparse,json,importlib.util
from copy import deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
spec=importlib.util.spec_from_file_location("div",HERE/"apply_remaining_exhaustive_divisions.py")
div=importlib.util.module_from_spec(spec)
spec.loader.exec_module(div)
W=div.W
P=div.PID
FIRST=["-2","-1","0","1","2","3","4","5","6","6.5","7","8","8.5","9","10","11","12","12.4","12.5","13"]

def source_ranges():
    sections=[json.loads(x) for x in (ROOT/"data/sections.jsonl").read_text(encoding="utf-8").splitlines() if x.strip()]
    wanted=[x for x in sections if x.get("kind")=="connection" and str(x.get("label")) in FIRST]
    starts={x["start"] for x in wanted}
    next_starts={}
    for i,x in enumerate(sections[:-1]):
        if x in wanted:
            next_starts[x["start"]]=sections[i+1]["start"]
    anchors={}
    needed=starts|set(next_starts.values())
    for line in (ROOT/"data/paragraphs.jsonl").open(encoding="utf-8"):
        r=json.loads(line)
        if r["id"] in needed:
            anchors[r["id"]]=r["para_id"]
    out=[]
    for x in wanted:
        out.append((str(x["label"]),anchors[x["start"]],anchors[next_starts[x["start"]]]))
    assert [x[0] for x in out]==FIRST,out
    return out

def position(body,pid):
    for i,x in enumerate(body):
        if any(p.get(P)==pid for p in x.iter(W+"p")):
            return i
    raise ValueError("missing boundary "+pid)

def scoped_children(root):
    body=root.find(W+"body");out=[]
    for label,lo,hi in source_ranges():
        a=position(body,lo);b=position(body,hi)
        out.append((label,list(body)[a:b]))
    return out

def target_tables(root):
    out=[]
    for label,items in scoped_children(root):
        for ch in items:
            if ch.tag==W+"tbl" and div.cap(ch) in div.TARGET_CAPS:
                out.append((label,ch))
    return out

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("word",type=Path)
    ap.add_argument("--out",type=Path,required=True)
    a=ap.parse_args()
    with ZipFile(a.word) as z:
        root=E.fromstring(z.read("word/document.xml"))
    raw=scoped_children(root)
    all_tables={n:0 for n in FIRST};captions={n:{} for n in FIRST};existing={n:0 for n in FIRST}
    for n,items in raw:
        for ch in items:
            if ch.tag!=W+"tbl":
                continue
            all_tables[n]+=1
            cp=div.cap(ch)
            captions[n][cp]=captions[n].get(cp,0)+1
            existing[n]+=sum(1 for x in ch.iter(W+"tbl") if div.cap(x)=="ContinuationExhaustiveDivision")
    work=deepcopy(root)
    stripped=div.strip_existing(work)
    targets=target_tables(work)
    selected={n:0 for n in FIRST}
    for n,t in targets:
        selected[n]+=1
    result={
      "range":"first-20-connections-in-document-order",
      "connections":FIRST,
      "all_tables_by_connection":all_tables,
      "captions_by_connection":captions,
      "selected_fitch_tables_by_connection":selected,
      "existing_divisions_by_connection":existing,
      "all_continuation_divisions_stripped_in_memory":stripped,
      "candidates":[]
    }
    for n,t in targets:
        rs=div.rows(t)
        for pi,r in enumerate(rs):
            if r["n"] is None or not div.explicit_candidate(r):
                continue
            st=div.structure(rs,pi)
            item={"connection":n,"caption":div.cap(t),"pid":r["pid"],"step":r["n"],"depth":r["depth"],"text":r["text"],"structure":None}
            if st is not None:
                item["structure"]={
                  "kind":st["kind"],"merge":st["merge"],
                  "branch1_first":rs[st["a"]]["n"],
                  "branch2_first":rs[st["b"]]["n"],
                  "common_step":rs[st["e"]]["n"] if st["e"]<len(rs) else None
                }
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
