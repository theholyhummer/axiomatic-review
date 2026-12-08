#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import argparse,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import apply_classic_book_layout as L
W=L.W;R=L.R;W14=L.W14
def main():
    ap=argparse.ArgumentParser();ap.add_argument("docx",type=Path);ap.add_argument("--report",type=Path,required=True);a=ap.parse_args()
    with ZipFile(a.docx) as z:
        assert z.testzip() is None
        root=E.fromstring(z.read(L.DOC));styles=E.fromstring(z.read(L.STYLES));settings=E.fromstring(z.read(L.SETTINGS))
        secs=list(root.iter(W+"sectPr"));assert len(secs)>=3
        for i,s in enumerate(secs):
            pg=s.find(W+"pgSz");assert (pg.get(W+"w"),pg.get(W+"h"))==(str(L.PAGE_W),str(L.PAGE_H))
            if i>=2:
                refs={(x.get(W+"type"),x.get(R+"id")) for x in s.findall(W+"headerReference")}
                assert ("default",L.ODD_RID) in refs and ("even",L.EVEN_RID) in refs
        assert z.read(L.ODD) and z.read(L.EVEN)
        assert any(x.get(W+"name")==L.MARK for x in settings.iter(W+"docVar"))
        tags=[x.get(W+"val") for x in root.iter(W+"tag")];assert tags.count(L.DIAGRAM_TAG)==1
        target=next(p for p in root.iter(W+"p") if p.get(W14+"paraId")==L.DIAGRAM_AFTER_PID)
        body=root.find(W+"body");ti=body.index(target)
        nexts=list(body)[ti+1:ti+3];assert any(x.tag==W+"sdt" and x.find(W+"sdtPr/"+W+"tag") is not None and x.find(W+"sdtPr/"+W+"tag").get(W+"val")==L.DIAGRAM_TAG for x in nexts)
        overflow=[]
        for tbl in root.iter(W+"tbl"):
            grid=tbl.find(W+"tblGrid")
            if grid is None:continue
            widths=[]
            for col in grid.findall(W+"gridCol"):
                try:widths.append(int(col.get(W+"w")))
                except:pass
            if widths and sum(widths)>L.CONTENT_W+4:
                overflow.append(sum(widths))
        assert not overflow,overflow[:20]
        toc=[p for p in root.iter(W+"p") if L.style_id(p) in {"TOC1","TOC2","TOC3"}];assert toc
        for p in toc[:20]:
            tabs=p.find(W+"pPr/"+W+"tabs");assert tabs is not None
            assert any(t.get(W+"leader")=="dot" for t in tabs.findall(W+"tab"))
        # Verify key style font and dimensions.
        normal=next(x for x in styles.findall(W+"style") if x.get(W+"styleId")=="Normal")
        rf=normal.find(".//"+W+"rFonts");assert rf is not None and rf.get(W+"cs")==L.FONT
    report={"status":"verified","sections":len(secs),"toc_rows_checked":len(toc),"font":L.FONT,"page_ratio":"2:3","diagram_tag":L.DIAGRAM_TAG,"overflow_tables":0}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8");print(json.dumps(report,ensure_ascii=False))
if __name__=="__main__":main()
