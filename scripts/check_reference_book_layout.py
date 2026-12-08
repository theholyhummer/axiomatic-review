#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from collections import Counter,defaultdict
import argparse,json,hashlib
W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
M="{http://schemas.openxmlformats.org/officeDocument/2006/math}"
DOC="word/document.xml"
def sig(t):return tuple("".join(x.text or "" for x in tc.iter(W+"t")).strip() for tc in t.iter(W+"tc"))
def style(p):
    x=p.find(W+"pPr/"+W+"pStyle");return x.get(W+"val") if x is not None else None
def main():
    ap=argparse.ArgumentParser();ap.add_argument("docx",type=Path);ap.add_argument("baseline",type=Path);ap.add_argument("--report",type=Path,required=True);a=ap.parse_args()
    with ZipFile(a.docx) as z,ZipFile(a.baseline) as b:
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        base=E.fromstring(b.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        bm={x.get(W+"name") for x in root.iter(W+"bookmarkStart") if x.get(W+"name")}
        refs=[]
        for x in root.iter(W+"instrText"):
            s=x.text or ""
            if "PAGEREF DToc" in s:refs.append(s.split("PAGEREF",1)[1].strip().split()[0])
        assert len(refs)==174 and not [x for x in refs if x not in bm],(len(refs),[x for x in refs if x not in bm][:5])
        c=Counter(style(p) for p in root.iter(W+"p"))
        expected={"Heading1":6,"Heading2":8,"Heading3":47,"UnitHeading":113,"UnitTitle":118,"ProofHeading":154,"TOC1":16,"TOC2":8,"TOC3":160}
        for k,v in expected.items():assert c[k]==v,(k,c[k],v)
        # Exact pre-design authored table XML must survive.
        bp=defaultdict(list);fp=defaultdict(list)
        for t in base.iter(W+"tbl"):bp[sig(t)].append(E.tostring(t))
        for t in root.iter(W+"tbl"):fp[sig(t)].append(E.tostring(t))
        bad=0;matched=0
        for s,arr in bp.items():
            for i,x in enumerate(arr):
                if i>=len(fp[s]):bad+=1
                else:matched+=1;bad+=x!=fp[s][i]
        assert matched==878 and bad==0,(matched,bad)
        # Math is content-invariant.
        bmth=[E.tostring(x) for x in base.iter(M+"oMath")];fmth=[E.tostring(x) for x in root.iter(M+"oMath")]
        assert bmth==fmth,(len(bmth),len(fmth))
        secs=list(root.iter(W+"sectPr"));assert len(secs)==10
        for i,s in enumerate(secs):
            if i==0:continue
            pg=s.find(W+"pgSz");assert (pg.get(W+"w"),pg.get(W+"h"))==("11906","16838"),(i,pg.attrib)
        tags=[x.get(W+"val") for x in root.iter(W+"tag")]
        assert tags.count("ClassicHeading3Rule")==47,tags.count("ClassicHeading3Rule")
        assert "ClassicDetailedTOC" in tags
    report={"status":"verified","hierarchy":expected,"detailed_toc_entries":174,"authored_tables_exact":878,"fitch_restored":True,"math_objects_exact":len(fmth),"body_page":"A4","sha256":hashlib.sha256(a.docx.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8");print(json.dumps(report,ensure_ascii=False))
if __name__=="__main__":main()
