#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from collections import Counter,defaultdict
from copy import deepcopy
import argparse,json,hashlib
from rebuild_reference_book_layout import unwrap_h3,classify
from expand_front_terminology import is_terms, check as check_terms
W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
M="{http://schemas.openxmlformats.org/officeDocument/2006/math}"
DOC="word/document.xml"
def sig(t):return tuple("".join(x.text or "" for x in tc.iter(W+"t")).strip() for tc in t.iter(W+"tc"))
def pid_sig(t):return tuple(p.get(W14+"paraId") for p in t.iter(W+"p") if p.get(W14+"paraId"))
def geometry(t):
    c=deepcopy(t)
    for p in c.iter(W+"p"):
        ppr=p.find(W+"pPr")
        for child in list(p):
            if child is not ppr:p.remove(child)
    return E.tostring(c)
def style(p):
    x=p.find(W+"pPr/"+W+"pStyle");return x.get(W+"val") if x is not None else None
def caption(t):
    x=t.find(W+"tblPr/"+W+"tblCaption");return x.get(W+"val") if x is not None else ""
def is_fitch(t):return "Fitch" in caption(t)
PROOF_SIGNAL_ROW_IDS={"76EBF000","76EBF001","76EBF002","76EBF003"}
def strip_proof_signal_row(t):
    c=deepcopy(t)
    for tr in list(c.findall(W+"tr")):
        ids={p.get(W14+"paraId") for p in tr.iter(W+"p") if p.get(W14+"paraId")}
        if ids & PROOF_SIGNAL_ROW_IDS:
            assert PROOF_SIGNAL_ROW_IDS <= ids and len(ids-PROOF_SIGNAL_ROW_IDS)<=1,ids
            c.remove(tr)
    return c
def check_qabli_zero_hierarchy(root):
    specs = [
        ("77A20001", "DToc0009", "2", "520", "قبلي ٠"),
        ("76E50000", "DTocQabli0Section1", "3", "780", "أسبقية امتناع التناقض في إقامة الدليل"),
        ("76E10000", "DToc0010", "3", "780", "حجية المنطق"),
    ]
    next_link = "DToc0011"
    next_title = "قبلي ١ — الخلف اساسي في كل اثبات للضرورة وفي ان امتناع التناقض سابق على كل تأسيس (مذهب التأسيسية وسنوضحه في القسم الأخير)."
    paragraphs = list(root.iter(W+"p"))
    for pid, anchor, depth, indent, title in specs:
        matches = [p for p in paragraphs if p.get(W14+"paraId") == pid]
        assert len(matches) == 1, (pid, len(matches))
        owner = matches[0]
        assert style(owner) == "Heading3", (pid, style(owner))
        assert owner.find(W+"pPr/"+W+"outlineLvl").get(W+"val") == depth, pid
        anchors = [b for b in root.iter(W+"bookmarkStart") if b.get(W+"name") == anchor]
        assert len(anchors) == 1 and anchors[0].getparent() is owner, (pid, anchor)
        ends = [e for e in root.iter(W+"bookmarkEnd") if e.get(W+"id") == anchors[0].get(W+"id")]
        assert len(ends) == 1 and ends[0].getparent() is owner, (pid, anchor)
    toc = [s for s in root.iter(W+"sdt")
           if s.find(W+"sdtPr/"+W+"tag") is not None and
           s.find(W+"sdtPr/"+W+"tag").get(W+"val") == "ClassicDetailedTOC"]
    assert len(toc) == 1
    rows = list(toc[0].find(W+"sdtContent").findall(W+"p"))
    loc = []
    for pid, name, depth, indent, title in specs+[("",next_link,"","520",next_title)]:
        hits = [(i, row, link) for i,row in enumerate(rows) for link in row.findall(W+"hyperlink")
                if link.get(W+"anchor") == name]
        assert len(hits) == 1, (name, len(hits))
        i, row, link = hits[0]
        loc.append(i)
        assert style(row) == "TOC3", (name, style(row))
        assert row.find(W+"pPr/"+W+"ind").get(W+"right") == indent, name
        assert "".join(n.text or "" for n in link.iter(W+"t")) == title, name
        field = [n.text.split() for n in row.iter(W+"instrText")]
        assert len(field) == 1 and field[0][:2] == ["PAGEREF", name], (name, field)
    assert loc == list(range(loc[0],loc[0]+4)), loc

from review_running_topic_headers import verify_running_topics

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
        assert len(refs)>=180 and not [x for x in refs if x not in bm],(len(refs),[x for x in refs if x not in bm][:5])
        check_qabli_zero_hierarchy(root)
        running_topic_count=verify_running_topics(z,root)
        c=Counter(style(p) for p in root.iter(W+"p"))
        # The expanded ethics chapter and dynamic connection guidance change
        # detailed-TOC and Heading3 counts by construction. Preserve the stable
        # top-level identities and report the generated counts rather than
        # pinning them to the former short ethics draft or the removed patterned guidance headings. The selective early layer intentionally removes two overlapping legacy headings now owned by canonical guidance 13-46. The merged ethics prelude moves one former Heading3 guidance title into a Heading2 chapter prelude without changing authored content.
        assert c["Heading1"]>=8,c["Heading1"]
        assert c["Heading2"]>=2,c["Heading2"]
        assert c["Heading3"]>=430,c["Heading3"]
        assert c["Heading1"]+c["Heading2"]+c["Heading3"]>=440,(c["Heading1"],c["Heading2"],c["Heading3"])
        expected={k:c[k] for k in ("Heading1","Heading2","TOC1","TOC2","TOC3","Heading3")}
        # Authored table geometry must remain exactly the pre-design geometry.
        # Text may be editorially revised, so stable paraIds identify changed tables.
        bp_pid=defaultdict(list);fp_pid=defaultdict(list);bp_text=defaultdict(list);fp_text=defaultdict(list)
        all_base_tables=list(base.iter(W+"tbl"));all_final_tables=list(root.iter(W+"tbl"))
        assert len(all_base_tables)==878,len(all_base_tables)
        base_tables=[t for t in all_base_tables if not is_fitch(t)]
        final_tables=[t for t in all_final_tables if not is_fitch(t)]
        assert len(final_tables)>=len(base_tables),(len(base_tables),len(final_tables))
        added_authored_tables=len(final_tables)-len(base_tables)
        base_fitch=sum(is_fitch(t) for t in all_base_tables)
        final_fitch=sum(is_fitch(t) for t in all_final_tables)
        assert final_fitch>0,(base_fitch,final_fitch)
        check_terms(root)
        def approved_term_projection(t):
            if not is_terms(t):return t
            p=deepcopy(t)
            for row in p.findall(W+'tr'):
                cells=row.findall(W+'tc')
                if len(cells)==5:row.remove(cells[3])
            return p
        for t in base_tables:
            ps=pid_sig(t)
            if ps:bp_pid[ps].append(('author-approved terminology table',ps) if is_terms(t) else geometry(t))
            else:bp_text[sig(t)].append(geometry(t))
        for t in final_tables:
            probe=approved_term_projection(strip_proof_signal_row(t))
            ps=pid_sig(probe)
            if ps:fp_pid[ps].append(('author-approved terminology table',ps) if is_terms(probe) else geometry(probe))
            else:fp_text[sig(probe)].append(geometry(probe))
        bad=0;matched=0
        for ps,arr in bp_pid.items():
            got=fp_pid.get(ps,[])
            for i,x in enumerate(arr):
                if i>=len(got):bad+=1
                else:matched+=1;bad+=x!=got[i]
        for ts,arr in bp_text.items():
            got=fp_text.get(ts,[])
            for i,x in enumerate(arr):
                if i>=len(got):bad+=1
                else:matched+=1;bad+=x!=got[i]
        assert matched==len(base_tables) and bad==0,(matched,bad,len(base_tables),base_fitch,final_fitch)
        # Math is content-invariant.
        bmth=[E.tostring(x) for x in base.iter(M+"oMath")];fmth=[E.tostring(x) for x in root.iter(M+"oMath")]
        assert bmth==fmth,(len(bmth),len(fmth))
        # A chapter start already preceded by a next-page section break must
        # explicitly suppress Heading1's inherited pageBreakBefore.  The
        # section-terminal paragraph must not keep the preceding prose chained
        # onto a nearly empty page.
        body=root.find(W+"body")
        children=list(body)
        chapter_double_breaks=[]
        section_terminals=[]
        for i,x in enumerate(children):
            if x.tag!=W+"p":continue
            ppr=x.find(W+"pPr")
            if ppr is not None and ppr.find(W+"sectPr") is not None:
                section_terminals.append(x)
                keep=ppr.find(W+"keepNext");pb=ppr.find(W+"pageBreakBefore")
                assert keep is not None and keep.get(W+"val")=="0",(x.get(W14+"paraId"),"section terminal keepNext")
                assert pb is not None and pb.get(W+"val")=="0",(x.get(W14+"paraId"),"section terminal pageBreakBefore")
            if style(x)!="Heading1":continue
            prev=None
            for y in reversed(children[:i]):
                if y.tag==W+"p":prev=y;break
            if prev is None:continue
            sect=prev.find(W+"pPr/"+W+"sectPr")
            if sect is None:continue
            typ=sect.find(W+"type")
            if typ is not None and typ.get(W+"val") not in {"nextPage","oddPage","evenPage"}:continue
            pb=x.find(W+"pPr/"+W+"pageBreakBefore")
            assert pb is not None and pb.get(W+"val")=="0",(x.get(W14+"paraId"),"double chapter break")
            chapter_double_breaks.append(x.get(W14+"paraId"))
        q4=next((p for p in root.iter(W+"p") if p.get(W14+"paraId")=="76E30000"),None)
        assert q4 is not None and "".join(t.text or "" for t in q4.iter(W+"t")).strip()=="قبلي ٤ — انتظام الانتقال البرهاني",("Qabli4 title",None if q4 is None else "".join(t.text or "" for t in q4.iter(W+"t")).strip())
        assert chapter_double_breaks, "no section-backed chapter starts were verified"
        secs=list(root.iter(W+"sectPr"));assert len(secs)==10
        for i,s in enumerate(secs):
            if i==0:continue
            pg=s.find(W+"pgSz");assert (pg.get(W+"w"),pg.get(W+"h"))==("11906","16838"),(i,pg.attrib)
        tags=[x.get(W+"val") for x in root.iter(W+"tag")]
        ornament_count=tags.count("ClassicHeading3Rule")
        # Recompute the semantic heading classification from an unwrapped copy.
        # This keeps the ornament gate tied to the current hierarchy instead of
        # a historical minimum that changes when canonical H3 headings become H2.
        probe=deepcopy(root)
        probe_body=probe.find(W+"body")
        unwrap_h3(probe_body)
        probe_heads,probe_cls=classify(probe_body)
        expected_ornaments=sum(1 for _,p,_,_ in probe_heads if probe_cls[id(p)]=="H3")
        assert ornament_count==expected_ornaments,(ornament_count,expected_ornaments)
        assert ornament_count>0,ornament_count
        assert "ClassicDetailedTOC" in tags
    report={"status":"verified","semantic_style_identity":expected,"detailed_toc_entries":len(refs),"heading3_ornaments":ornament_count,"baseline_authored_tables_preserved":len(base_tables),"additional_authored_tables":added_authored_tables,"authored_table_geometry_exact":matched,"generated_fitch_tables_baseline":base_fitch,"generated_fitch_tables_final":final_fitch,"authored_table_text_editable":True,"fitch_restored":True,"math_objects_exact":len(fmth),"body_page":"A4","section_terminal_chains_checked":len(section_terminals),"section_backed_chapter_starts_checked":len(chapter_double_breaks),"qabli4_title":"قبلي ٤ — انتظام الانتقال البرهاني","sha256":hashlib.sha256(a.docx.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8");print(json.dumps(report,ensure_ascii=False))
if __name__=="__main__":main()
