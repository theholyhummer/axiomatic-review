#!/usr/bin/env python3
"""Replace the existing first-page cover image with the author-supplied cover.

Only the first cover section geometry and its existing image media slot change.
All book text, anchors, fields, math, Fitch tables, relationships and later
section geometry are preserved byte-for-byte at the XML-node level.
"""
from __future__ import annotations
import argparse,base64,hashlib,json,struct
from copy import copy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
A="{http://schemas.openxmlformats.org/drawingml/2006/main}"
WP="{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}"
R="{http://schemas.openxmlformats.org/officeDocument/2006/relationships}"
PR="{http://schemas.openxmlformats.org/package/2006/relationships}"
DOC="word/document.xml"
RELS="word/_rels/document.xml.rels"
EXPECTED_COVER_SHA256="09aca85cda7fcf6471f54a095286da3cbfabb2d78bf7f15d887676981d80d79c"
EXPECTED_PIXELS=(1024,1536)
EMU_PER_TWIP=635

def jpeg_size(data:bytes):
    assert data[:2]==b"\xff\xd8"
    i=2
    while i+9<len(data):
        if data[i]!=0xFF:
            i+=1;continue
        while i<len(data) and data[i]==0xFF:i+=1
        marker=data[i];i+=1
        if marker in {0xD8,0xD9}:continue
        if i+2>len(data):break
        n=struct.unpack(">H",data[i:i+2])[0]
        if marker in set(range(0xC0,0xC4))|set(range(0xC5,0xC8))|set(range(0xC9,0xCC))|set(range(0xCD,0xD0)):
            h,w=struct.unpack(">HH",data[i+3:i+7]);return w,h
        i+=n
    raise AssertionError("JPEG dimensions not found")

def load_cover(path:Path):
    raw="".join(path.read_text(encoding="ascii").split())
    data=base64.b64decode(raw,validate=True)
    assert hashlib.sha256(data).hexdigest()==EXPECTED_COVER_SHA256
    assert jpeg_size(data)==EXPECTED_PIXELS
    return data

def first_cover(root,rels):
    body=root.find(W+"body");first=body[0]
    blip=first.find(".//"+A+"blip");assert blip is not None
    rid=blip.get(R+"embed");assert rid
    relation=next(x for x in rels if x.get("Id")==rid)
    assert relation.get("Type","").endswith("/image")
    target=relation.get("Target");assert target
    media="word/"+target if not target.startswith("/") else target.lstrip("/")
    sect=first.find(".//"+W+"sectPr");assert sect is not None
    pg=sect.find(W+"pgSz");mar=sect.find(W+"pgMar")
    assert pg is not None and mar is not None
    return first,sect,pg,mar,media

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("input",type=Path);ap.add_argument("output",type=Path)
    ap.add_argument("--cover-b64",type=Path,required=True)
    ap.add_argument("--report",type=Path,required=True)
    a=ap.parse_args()
    cover=load_cover(a.cover_b64)
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        rels=E.fromstring(z.read(RELS),E.XMLParser(remove_blank_text=False))
        first,sect,pg,mar,media=first_cover(root,rels)
        assert media in z.namelist(),media
        old_later=[E.tostring(x) for x in root.iter(W+"sectPr")][1:]
        old_text=[(p.get("{http://schemas.microsoft.com/office/word/2010/wordml}paraId"),"".join(t.text or "" for t in p.iter(W+"t"))) for p in root.iter(W+"p")]
        old_math=[E.tostring(x) for x in root.iter("{http://schemas.openxmlformats.org/officeDocument/2006/math}oMath")]
        height=int(pg.get(W+"h"));width=round(height*EXPECTED_PIXELS[0]/EXPECTED_PIXELS[1])
        pg.set(W+"w",str(width));pg.set(W+"h",str(height))
        for key in ("top","right","bottom","left","header","footer","gutter"):mar.set(W+key,"0")
        cx=width*EMU_PER_TWIP;cy=height*EMU_PER_TWIP
        ext=first.find(".//"+WP+"extent");assert ext is not None
        ext.set("cx",str(cx));ext.set("cy",str(cy))
        aext=first.find(".//"+A+"xfrm/"+A+"ext")
        if aext is not None:aext.set("cx",str(cx));aext.set("cy",str(cy))
        for q in (".//"+WP+"positionH/"+WP+"posOffset",".//"+WP+"positionV/"+WP+"posOffset"):
            x=first.find(q)
            if x is not None:x.text="0"
        src=first.find(".//"+A+"srcRect")
        if src is not None:
            for k in ("l","t","r","b"):src.attrib.pop(k,None)
        newdoc=E.tostring(root,encoding="UTF-8",xml_declaration=True,standalone=True)
        a.output.parent.mkdir(parents=True,exist_ok=True)
        with ZipFile(a.output,"w") as out:
            out.comment=z.comment
            for info in z.infolist():
                if info.filename==DOC:data=newdoc
                elif info.filename==media:data=cover
                else:data=z.read(info.filename)
                out.writestr(copy(info),data)
    with ZipFile(a.output) as z:
        assert z.testzip() is None
        rr=E.fromstring(z.read(DOC))
        assert [E.tostring(x) for x in rr.iter(W+"sectPr")][1:]==old_later
        assert [(p.get("{http://schemas.microsoft.com/office/word/2010/wordml}paraId"),"".join(t.text or "" for t in p.iter(W+"t"))) for p in rr.iter(W+"p")]==old_text
        assert [E.tostring(x) for x in rr.iter("{http://schemas.openxmlformats.org/officeDocument/2006/math}oMath")]==old_math
        changed=[n for n in z.namelist() if ZipFile(a.input).read(n)!=z.read(n)]
    report={
      "status":"applied",
      "cover_sha256":EXPECTED_COVER_SHA256,
      "cover_pixels":list(EXPECTED_PIXELS),
      "cover_page_twips":[width,height],
      "cover_ratio":"2:3",
      "margins_zero":True,
      "changed_parts":changed,
      "text_anchors_math_preserved":True,
      "later_section_geometry_preserved":True,
      "output_sha256":hashlib.sha256(a.output.read_bytes()).hexdigest()
    }
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,ensure_ascii=False))

if __name__=="__main__":main()
