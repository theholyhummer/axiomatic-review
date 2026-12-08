#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from collections import defaultdict
from copy import deepcopy,copy
import argparse,hashlib,json

W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
DOC="word/document.xml"

def sig(t):
    return tuple("".join(x.text or "" for x in tc.iter(W+"t")).strip() for tc in t.iter(W+"tc"))

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("current",type=Path);ap.add_argument("baseline",type=Path);ap.add_argument("output",type=Path)
    ap.add_argument("--report",type=Path,required=True)
    a=ap.parse_args()
    with ZipFile(a.baseline) as zb,ZipFile(a.current) as zc:
        br=E.fromstring(zb.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        cr=E.fromstring(zc.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        pool=defaultdict(list)
        for t in br.iter(W+"tbl"):pool[sig(t)].append(t)
        restored=0
        for t in list(cr.iter(W+"tbl")):
            s=sig(t)
            if pool.get(s):
                src=pool[s].pop(0);par=t.getparent();idx=par.index(t);par.remove(t);par.insert(idx,deepcopy(src));restored+=1
        assert restored==878,restored
        bs=list(br.iter(W+"sectPr"));cs=list(cr.iter(W+"sectPr"));assert len(bs)==len(cs)
        for i,(b,c) in enumerate(zip(bs,cs)):
            if i==0:continue
            for tag in ("pgSz","pgMar","cols","docGrid"):
                src=b.find(W+tag)
                if src is None:continue
                old=c.find(W+tag)
                if old is not None:c.remove(old)
                pos=0;kids=list(c)
                while pos<len(kids) and kids[pos].tag in {W+"headerReference",W+"footerReference",W+"pgNumType"}:pos+=1
                c.insert(pos,deepcopy(src))
        xml=E.tostring(cr,encoding="UTF-8",xml_declaration=True,standalone=True)
        a.output.parent.mkdir(parents=True,exist_ok=True)
        with ZipFile(a.output,"w") as out:
            out.comment=zc.comment
            for info in zc.infolist():out.writestr(copy(info),xml if info.filename==DOC else zc.read(info.filename))
    report={"status":"restored","authored_tables_restored":restored,"baseline_tables":878,"body_geometry":"preclassic","sha256":hashlib.sha256(a.output.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8");print(json.dumps(report,ensure_ascii=False))

if __name__=="__main__":main()
