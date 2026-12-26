#!/usr/bin/env python3
"""Replace the existing first-page cover with the exact author supplied JPEG."""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
from io import BytesIO
from PIL import Image
from copy import copy
from pathlib import Path
from zipfile import ZipFile

from lxml import etree as E

W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
A="{http://schemas.openxmlformats.org/drawingml/2006/main}"
WP="{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}"
R="{http://schemas.openxmlformats.org/officeDocument/2006/relationships}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
M="{http://schemas.openxmlformats.org/officeDocument/2006/math}"
DOC="word/document.xml"
RELS="word/_rels/document.xml.rels"
CONTENT_TYPES="[Content_Types].xml"
EXPECTED_COVER_SHA256="8a975365d89ecd8473dbf93c1e188cce13dd4775d0c9d478c4993590b59570ca"
EXPECTED_PIXELS=(1365,2048)
COVER_MEDIA="word/media/author-cover.jpg"
EMU_PER_TWIP=635

def load_cover(path:Path):
    raw="".join(path.read_text(encoding="ascii").split())
    data=base64.b64decode(raw,validate=True)
    assert hashlib.sha256(data).hexdigest()==EXPECTED_COVER_SHA256
    with Image.open(BytesIO(data)) as image:
        assert image.format=="JPEG" and image.size==EXPECTED_PIXELS
        image.verify()
    return data

def first_cover(root,rels):
    body=root.find(W+"body")
    assert body is not None and len(body)>0
    first=body[0]
    blip=first.find(".//"+A+"blip")
    assert blip is not None
    rid=blip.get(R+"embed")
    assert rid
    relation=next(x for x in rels if x.get("Id")==rid)
    assert relation.get("Type","").endswith("/image")
    target=relation.get("Target")
    assert target
    media=("word/"+target).replace("word/../","") if not target.startswith("/") else target.lstrip("/")
    sect=first.find(".//"+W+"sectPr")
    assert sect is not None
    pg=sect.find(W+"pgSz")
    mar=sect.find(W+"pgMar")
    assert pg is not None and mar is not None
    return first,sect,pg,mar,relation,media

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("input",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--cover-b64",type=Path,required=True)
    ap.add_argument("--report",type=Path,required=True)
    args=ap.parse_args()
    cover=load_cover(args.cover_b64)

    with ZipFile(args.input) as src:
        root=E.fromstring(src.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        rels=E.fromstring(src.read(RELS),E.XMLParser(remove_blank_text=False))
        first,sect,pg,mar,relation,old_media=first_cover(root,rels)
        assert old_media in src.namelist(),old_media
        assert any(t.get("Extension")=="jpg" and t.get("ContentType")=="image/jpeg"
                   for t in E.fromstring(src.read(CONTENT_TYPES)))

        later_sections_before=[E.tostring(x) for x in root.iter(W+"sectPr")][1:]
        text_before=[(p.get(W14+"paraId"),"".join(t.text or "" for t in p.iter(W+"t"))) for p in root.iter(W+"p")]
        math_before=[E.tostring(x) for x in root.iter(M+"oMath")]

        relation.set("Target","media/author-cover.jpg")
        height=int(pg.get(W+"h"))
        width=round(height*2/3)  # Keep the 2:3 cover page despite pixel rounding in the source.
        pg.set(W+"w",str(width))
        pg.set(W+"h",str(height))
        for key in ("top","right","bottom","left","header","footer","gutter"):
            mar.set(W+key,"0")

        cx=width*EMU_PER_TWIP
        cy=height*EMU_PER_TWIP
        extent=first.find(".//"+WP+"extent")
        assert extent is not None
        extent.set("cx",str(cx))
        extent.set("cy",str(cy))
        drawing_extent=first.find(".//"+A+"xfrm/"+A+"ext")
        if drawing_extent is not None:
            drawing_extent.set("cx",str(cx))
            drawing_extent.set("cy",str(cy))
        for query in (".//"+WP+"positionH/"+WP+"posOffset",".//"+WP+"positionV/"+WP+"posOffset"):
            node=first.find(query)
            if node is not None:
                node.text="0"
        src_rect=first.find(".//"+A+"srcRect")
        if src_rect is not None:
            for key in ("l","t","r","b"):
                src_rect.attrib.pop(key,None)

        document_xml=E.tostring(root,encoding="UTF-8",xml_declaration=True,standalone=True)
        rels_xml=E.tostring(rels,encoding="UTF-8",xml_declaration=True,standalone=True)

        args.output.parent.mkdir(parents=True,exist_ok=True)
        with ZipFile(args.output,"w") as out:
            out.comment=src.comment
            wrote_cover=False
            for info in src.infolist():
                if info.filename==DOC:
                    data=document_xml
                elif info.filename==RELS:
                    data=rels_xml
                elif info.filename==old_media=="word/media/author-cover.png":
                    assert COVER_MEDIA not in src.namelist()
                    assert src.read(RELS).count(b'media/author-cover.png')==1
                    info=copy(info)
                    info.filename=COVER_MEDIA
                    data=cover
                    wrote_cover=True
                elif info.filename==COVER_MEDIA:
                    data=cover
                    wrote_cover=True
                else:
                    data=src.read(info.filename)
                out.writestr(copy(info),data)
            if not wrote_cover:
                out.writestr(COVER_MEDIA,cover)

    with ZipFile(args.output) as out,ZipFile(args.input) as before:
        assert out.testzip() is None
        root2=E.fromstring(out.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        rels2=E.fromstring(out.read(RELS),E.XMLParser(remove_blank_text=False))
        first2,sect2,pg2,mar2,relation2,media2=first_cover(root2,rels2)
        assert media2==COVER_MEDIA
        assert relation2.get("Target")=="media/author-cover.jpg"
        assert out.read(COVER_MEDIA)==cover
        assert [E.tostring(x) for x in root2.iter(W+"sectPr")][1:]==later_sections_before
        assert [(p.get(W14+"paraId"),"".join(t.text or "" for t in p.iter(W+"t"))) for p in root2.iter(W+"p")]==text_before
        assert [E.tostring(x) for x in root2.iter(M+"oMath")]==math_before
        names=set(before.namelist())|set(out.namelist())
        changed=[n for n in sorted(names) if n not in before.namelist() or n not in out.namelist() or before.read(n)!=out.read(n)]

    report={
        "status":"applied",
        "cover_sha256":EXPECTED_COVER_SHA256,
        "cover_pixels":list(EXPECTED_PIXELS),
        "cover_page_twips":[width,height],
        "cover_ratio":"2:3",
        "margins_zero":True,
        "cover_media":COVER_MEDIA,
        "old_cover_media":old_media,
        "changed_parts":changed,
        "text_anchors_math_preserved":True,
        "later_section_geometry_preserved":True,
        "output_sha256":hashlib.sha256(args.output.read_bytes()).hexdigest(),
    }
    args.report.parent.mkdir(parents=True,exist_ok=True)
    args.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,ensure_ascii=False))

if __name__=="__main__":
    main()
