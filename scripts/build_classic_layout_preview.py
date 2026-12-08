#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy,deepcopy
from lxml import etree as E
import argparse

W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
DOC="word/document.xml"
DIAGRAM_TAG="ClassicParadoxDiagram"
PARADOX_PID="421FE9E6"

def is_toc(node):
    return any("TOC" in (x.text or "") for x in node.iter(W+"instrText"))

def para_id(node):
    if node.tag==W+"p":return node.get(W14+"paraId")
    return None

def main():
    ap=argparse.ArgumentParser();ap.add_argument("input",type=Path);ap.add_argument("output",type=Path)
    a=ap.parse_args()
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read(DOC));body=root.find(W+"body");children=list(body)
        cover=children[0]
        toc=next((x for x in children if is_toc(x)),None)
        assert toc is not None
        paradox_idx=next(i for i,x in enumerate(children) if para_id(x)==PARADOX_PID)
        diagram=next((x for x in children[paradox_idx+1:paradox_idx+5] if x.tag==W+"sdt" and (lambda t:t is not None and t.get(W+"val")==DIAGRAM_TAG)(x.find(W+"sdtPr/"+W+"tag"))),None)
        assert diagram is not None
        # Body sample: first normal text after the native TOC.
        toc_idx=children.index(toc)
        sample=[]
        for x in children[toc_idx+1:]:
            if x.tag==W+"sectPr":continue
            sample.append(x)
            if len(sample)>=28:break
        terminal=next(x for x in reversed(children) if x.tag==W+"sectPr")
        kept=[cover,toc]+sample+[children[paradox_idx],diagram,terminal]
        newbody=E.Element(W+"body")
        for x in kept:newbody.append(deepcopy(x))
        root.replace(body,newbody)
        xml=E.tostring(root,encoding="UTF-8",xml_declaration=True,standalone=True)
        a.output.parent.mkdir(parents=True,exist_ok=True)
        with ZipFile(a.output,"w") as out:
            out.comment=z.comment
            for info in z.infolist():
                out.writestr(copy(info),xml if info.filename==DOC else z.read(info.filename))
    print({"preview_nodes":len(kept),"has_toc":True,"has_paradox_diagram":True})
if __name__=="__main__":main()
