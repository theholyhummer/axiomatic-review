#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy,deepcopy
from lxml import etree as E
import argparse

W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
DOC="word/document.xml"
DOC_RELS="word/_rels/document.xml.rels"
R="{http://schemas.openxmlformats.org/officeDocument/2006/relationships}"
PR="{http://schemas.openxmlformats.org/package/2006/relationships}"
DIAGRAM_TAG="ClassicParadoxDiagram"
HEADING3_TAG="ClassicHeading3Rule"
PARADOX_PID="421FE9E6"

def is_toc(node):
    return any("TOC" in (x.text or "") for x in node.iter(W+"instrText"))

def para_id(node):
    if node.tag==W+"p":return node.get(W14+"paraId")
    return None

def style_id(node):
    if node.tag!=W+"p":return None
    x=node.find(W+"pPr/"+W+"pStyle")
    return x.get(W+"val") if x is not None else None

def page_break():
    p=E.Element(W+"p");r=E.SubElement(p,W+"r");br=E.SubElement(r,W+"br");br.set(W+"type","page");return p

def compact_toc(toc):
    x=deepcopy(toc)
    content=x.find(W+"sdtContent")
    if content is None:return x
    kept=0
    for child in list(content):
        if child.tag==W+"p" and kept<24:
            kept+=1
            continue
        content.remove(child)
    return x

def main():
    ap=argparse.ArgumentParser();ap.add_argument("input",type=Path);ap.add_argument("output",type=Path)
    a=ap.parse_args()
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read(DOC));body=root.find(W+"body");children=list(body)
        cover=children[0]
        toc=next((x for x in children if is_toc(x)),None)
        assert toc is not None
        toc_small=compact_toc(toc)
        paradox_idx=next(i for i,x in enumerate(children) if para_id(x)==PARADOX_PID)
        diagram=next((x for x in children[paradox_idx+1:paradox_idx+5] if x.tag==W+"sdt" and (lambda t:t is not None and t.get(W+"val")==DIAGRAM_TAG)(x.find(W+"sdtPr/"+W+"tag"))),None)
        assert diagram is not None
        # Keep the native ruled Heading3 ornament itself plus nearby body.
        def tagged(node,value):
            if node.tag!=W+"sdt":return False
            t=node.find(W+"sdtPr/"+W+"tag")
            return t is not None and t.get(W+"val")==value
        h3_idx=next(i for i,x in enumerate(children) if tagged(x,HEADING3_TAG))
        h3_sample=[]
        for x in children[h3_idx:h3_idx+8]:
            if x.tag!=W+"sectPr":h3_sample.append(x)
        terminal=next(x for x in reversed(children) if x.tag==W+"sectPr")
        kept=[cover,page_break(),toc_small,page_break()]+h3_sample+[page_break(),children[paradox_idx],diagram,terminal]
        newbody=E.Element(W+"body")
        for x in kept:newbody.append(deepcopy(x))
        root.replace(body,newbody)
        xml=E.tostring(root,encoding="UTF-8",xml_declaration=True,standalone=True)

        # Prune image parts that were referenced only by removed body content.
        # This keeps the preview tiny while preserving the exact cover and all
        # relationships required by the retained Word nodes.
        rels=E.fromstring(z.read(DOC_RELS))
        used_rids=set()
        for el in root.iter():
            for attr,val in el.attrib.items():
                if attr in {R+"id",R+"embed",R+"link"} and val:
                    used_rids.add(val)
        removed_media=set()
        for rel in list(rels):
            if rel.get("Type","").endswith("/image") and rel.get("Id") not in used_rids:
                target=rel.get("Target","")
                if target.startswith("media/"):
                    removed_media.add("word/"+target)
                rels.remove(rel)
        relxml=E.tostring(rels,encoding="UTF-8",xml_declaration=True,standalone=True)
        a.output.parent.mkdir(parents=True,exist_ok=True)
        with ZipFile(a.output,"w") as out:
            out.comment=z.comment
            for info in z.infolist():
                if info.filename in removed_media:
                    continue
                if info.filename==DOC:data=xml
                elif info.filename==DOC_RELS:data=relxml
                else:data=z.read(info.filename)
                out.writestr(copy(info),data)
    print({"preview_nodes":len(kept),"toc_rows":24,"has_heading3_sample":True,"has_paradox_diagram":True,"pruned_media":len(removed_media)})
if __name__=="__main__":main()
