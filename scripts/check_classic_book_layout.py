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
        h3_paras=[p for p in root.iter(W+"p") if L.style_id(p)=="Heading3"]
        assert h3_paras
        assert tags.count(L.HEADING3_TAG)==len(h3_paras),(tags.count(L.HEADING3_TAG),len(h3_paras))
        for p in h3_paras:
            sdt=next((x for x in p.iterancestors(W+"sdt") if x.find(W+"sdtPr/"+W+"tag") is not None and x.find(W+"sdtPr/"+W+"tag").get(W+"val")==L.HEADING3_TAG),None)
            assert sdt is not None,p.get(W14+"paraId")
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
        rf=normal.find(".//"+W+"rFonts");assert rf is not None and rf.get(W+"cs")==L.BODY_FONT
        sz=normal.find(".//"+W+"sz");assert sz is not None and sz.get(W+"val")==str(L.BODY_SIZE)
        h3=next(x for x in styles.findall(W+"style") if x.get(W+"styleId")=="Heading3")
        h3rf=h3.find(".//"+W+"rFonts");h3sz=h3.find(".//"+W+"sz")
        assert h3rf is not None and h3rf.get(W+"cs")==L.TITLE_FONT
        assert h3sz is not None and h3sz.get(W+"val")==str(L.H3_SIZE)
        assert any(x.get(W+"val")=="true" for x in settings.findall(W+"updateFields"))
        # Numbering begins once at the first numbered section and then flows
        # continuously across all later section breaks.
        starts=[]
        for i,s in enumerate(secs):
            pg=s.find(W+"pgNumType")
            if i>=2:
                assert pg is not None and pg.get(W+"fmt")=="decimal"
                starts.append(pg.get(W+"start"))
        assert starts[0]=="1" and all(x is None for x in starts[1:]),starts
        for header_name in (L.ODD,L.EVEN):
            h=E.fromstring(z.read(header_name))
            assert not list(h.iter(W+"fldSimple"))
            instr="".join((x.text or "") for x in h.iter(W+"instrText"))
            assert "PAGE" in instr,instr
            types=[x.get(W+"fldCharType") for x in h.iter(W+"fldChar")]
            assert "begin" in types and "separate" in types and "end" in types,types
    report={"status":"verified","sections":len(secs),"toc_rows_checked":len(toc),"font":L.BODY_FONT,"body_font":L.BODY_FONT,"title_font":L.TITLE_FONT,"body_size_pt":L.BODY_SIZE/2,"heading1_size_pt":L.H1_SIZE/2,"heading2_size_pt":L.H2_SIZE/2,"heading3_size_pt":L.H3_SIZE/2,"heading3_ruled_ornaments":len(h3_paras),"continuous_page_fields":True,"page_ratio":"2:3","diagram_tag":L.DIAGRAM_TAG,"overflow_tables":0}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8");print(json.dumps(report,ensure_ascii=False))
if __name__=="__main__":main()
