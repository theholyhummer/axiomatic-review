#!/usr/bin/env python3
"""Verify the exact author JPEG is the full first-page cover and later geometry is intact."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import argparse
import hashlib
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import apply_user_cover as cover
from reviewed_qabli_fitch import check_reviewed_qabli_fitch

W=cover.W
WP=cover.WP

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("docx",type=Path)
    ap.add_argument("--cover-b64",type=Path,required=True)
    ap.add_argument("--report",type=Path,required=True)
    args=ap.parse_args()
    expected=cover.load_cover(args.cover_b64)

    with ZipFile(args.docx) as z:
        root=E.fromstring(z.read(cover.DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        rels=E.fromstring(z.read(cover.RELS),E.XMLParser(remove_blank_text=False))
        first,sect,pg,mar,relation,media=cover.first_cover(root,rels)
        width=int(pg.get(W+"w"))
        height=int(pg.get(W+"h"))
        assert (width,height)==(round(height*2/3),height)
        assert all(mar.get(W+k)=="0" for k in ("top","right","bottom","left","header","footer","gutter"))
        extent=first.find(".//"+WP+"extent")
        assert extent is not None
        assert (int(extent.get("cx")),int(extent.get("cy")))==(width*cover.EMU_PER_TWIP,height*cover.EMU_PER_TWIP)
        assert relation.get("Target")=="media/author-cover.jpg"
        assert media==cover.COVER_MEDIA
        assert z.read(media)==expected
        assert hashlib.sha256(z.read(media)).hexdigest()==cover.EXPECTED_COVER_SHA256
        for query in (".//"+WP+"positionH/"+WP+"posOffset",".//"+WP+"positionV/"+WP+"posOffset"):
            node=first.find(query)
            if node is not None:
                assert (node.text or "0").strip()=="0"
        assert width*3==height*2
        for axis in ("positionH","positionV"):
            pos=first.find(".//"+WP+axis)
            assert pos.get("relativeFrom")=="page" and pos.findtext(WP+"posOffset")=="0"
        crop=first.find(".//"+cover.A+"srcRect")
        assert crop is None or all(int(v)==0 for v in crop.attrib.values())
        assert len(list(root.iter(W+"sectPr")))>=2
        reviewed_rails=check_reviewed_qabli_fitch(root)

    report={
        "status":"verified",
        "cover_media":media,
        "cover_pixels":list(cover.EXPECTED_PIXELS),
        "cover_page_twips":[width,height],
        "full_bleed_zero_margins":True,
        "cover_sha256":cover.EXPECTED_COVER_SHA256,
    }
    if reviewed_rails is not None:
        report["reviewed_qabli_fitch"]=reviewed_rails
    args.report.parent.mkdir(parents=True,exist_ok=True)
    args.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,ensure_ascii=False))

if __name__=="__main__":
    main()
