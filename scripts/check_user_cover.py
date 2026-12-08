#!/usr/bin/env python3
"""Final structural gate for the author supplied first-page cover."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import argparse,base64,hashlib,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import apply_user_cover as cover

W=cover.W;A=cover.A;WP=cover.WP
def main():
    ap=argparse.ArgumentParser();ap.add_argument("docx",type=Path);ap.add_argument("--cover-b64",type=Path,required=True);ap.add_argument("--report",type=Path,required=True);a=ap.parse_args()
    expected=cover.load_cover(a.cover_b64)
    with ZipFile(a.docx) as z:
        root=E.fromstring(z.read(cover.DOC));rels=E.fromstring(z.read(cover.RELS))
        first,sect,pg,mar,relation,media=cover.first_cover(root,rels)
        w=int(pg.get(W+"w"));h=int(pg.get(W+"h"))
        assert (w,h)==(round(h*2/3),h),(w,h)
        assert all(mar.get(W+k)=="0" for k in ("top","right","bottom","left","header","footer","gutter"))
        ext=first.find(".//"+WP+"extent");assert ext is not None
        assert (int(ext.get("cx")),int(ext.get("cy")))==(w*cover.EMU_PER_TWIP,h*cover.EMU_PER_TWIP)
        assert relation.get("Target")=="media/author-cover.png"\n        assert media=="word/media/author-cover.png"\n        assert hashlib.sha256(z.read(media)).hexdigest()==cover.EXPECTED_COVER_SHA256
        assert z.read(media)==expected
        for q in (".//"+WP+"positionH/"+WP+"posOffset",".//"+WP+"positionV/"+WP+"posOffset"):
            x=first.find(q)
            if x is not None:assert (x.text or "0").strip()=="0"
        assert len(list(root.iter(W+"sectPr")))>=2
    report={"status":"verified","cover_media":media,"cover_pixels":[1024,1536],"cover_page_twips":[w,h],"full_bleed_zero_margins":True,"cover_sha256":cover.EXPECTED_COVER_SHA256}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8");print(json.dumps(report,ensure_ascii=False))
if __name__=="__main__":main()
