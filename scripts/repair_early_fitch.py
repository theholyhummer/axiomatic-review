#!/usr/bin/env python3
"""Repair early RTL Fitch carriers from explicit anchored intervals; audit actual Word."""
import argparse, hashlib, json, re
from copy import copy, deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import continuous_fitch as f

W,P=f.W,f.P
CAP='EarlyFitchContinuous'
CAPS={'QabliFitch','MainFitchContinuous','WaslFitchContinuous','WaslFitchThroughTen',CAP}
PROTECTED_DIV_CAPS={'QabliExhaustiveDivision','QabliDivisionConnector','QabliDivisionBranchProof','PropositionExhaustiveDivision','PropositionDivisionConnector','PropositionDivisionBranchProof','ContinuationExhaustiveDivision','ContinuationDivisionConnector','ContinuationDivisionBranchProof'}
ROOT=Path(__file__).resolve().parents[1]
NUM=re.compile(r'^\s*(\d+)(?:[.)،:]\s*|\s+)')
MARK=re.compile(r'فرض الخلف|فرض اختبار|فرض موقت|فرض مؤقت|(?:^|\s)(?:و?لنف(?:ت)?رض|افترض|يضاف .* فرضا)|حصر|فيرد الفرض|فيسقط الفرض|باطل بالخلف')
NOTICE=re.compile(r'^إشارة\s*[-–—]\s*توضيح$')
def number(p):
    m=NUM.match(f.txt(p))
    return int(m[1]) if m else None
def edges(c):
    bd=c.find(W+'tcPr/'+W+'tcBorders')
    return set() if bd is None else {E.QName(e).localname for e in bd if e.get(W+'val')=='single'}
def canonical(root):
    # QabliFitch split the literal number into a separate, unanchored paragraph.
    # Count the original numbered paragraph once, preserving the exact prefix.
    # Author-verified exhaustive-division carriers are a protected final geometry.
    prefixes={}; skip=set();protected_qabli=any(f.cap(t)=='QabliExhaustiveDivision' for t in root.iter(W+'tbl'))
    for t in root.iter(W+'tbl'):
        if f.cap(t)!='QabliFitch':continue
        if protected_qabli:
            skip.update(t.iter(W+'p'));continue
        for tr in t.findall(W+'tr'):
            cs=tr.findall(W+'tc')
            ps=[p for p in cs[-1].iter(W+'p') if p.get(P)]
            assert len(ps)==1
            ns=list(cs[0].iter(W+'p'))
            assert all(not p.get(P) for p in ns)
            prefixes[ps[0].get(P)]=''.join(f.txt(p) for p in ns)
            skip.update(ns)
    return [(p.get(P),prefixes.get(p.get(P),'')+f.txt(p)) for p in root.iter(W+'p') if p not in skip and (p.get(P) or f.txt(p))]
def position(b,k):
    return next(i for i,x in enumerate(b) if x.get(P)==k or any(p.get(P)==k for p in x.iter(W+'p')))
def table_pid_key(t):
    return tuple(p.get(P) for p in t.iter(W+'p') if p.get(P))
def center(p):
    pr=p.find(W+'pPr')
    if pr is None:pr=E.Element(W+'pPr');p.insert(0,pr)
    f.prop(pr,'bidi',val=1);f.prop(pr,'jc',val='center');f.prop(pr,'ind',left=0,right=0,firstLine=0);f.order(pr,f.PO)
def weight(p,bold):
    for r in p.iter(W+'r'):
        if not any(t.text for t in r.iter(W+'t')):continue
        pr=r.find(W+'rPr')
        if pr is None:pr=E.Element(W+'rPr');r.insert(0,pr)
        for k in ('b','bCs'):
            for old in pr.findall(W+k):pr.remove(old)
        i=0
        while i<len(pr) and pr[i].tag in (W+'rStyle',W+'rFonts'):i+=1
        for k in ('b','bCs'):
            e=E.Element(W+k,{W+'val':'1' if bold else '0'});pr.insert(i,e);i+=1
def notice(p,heading):
    center(p);pr=p.find(W+'pPr')
    f.prop(pr,'pStyle',val='Heading3' if heading else 'Normal')
    if heading:f.prop(pr,'keepNext',val=1);f.prop(pr,'keepLines',val=1);f.prop(pr,'outlineLvl',val=2)
    else:
        for k in ('keepNext','pageBreakBefore'):
            for e in pr.findall(W+k):pr.remove(e)
        f.prop(pr,'outlineLvl',val=9)
    f.order(pr,f.PO);weight(p,heading)
def run(root,manifest):
    before=canonical(root);b=root.find(W+'body');protected_qabli=any(f.cap(t)=='QabliExhaustiveDivision' for t in root.iter(W+'tbl'));protected_propositions=any(f.cap(t)=='PropositionExhaustiveDivision' for t in root.iter(W+'tbl'))
    math_before=[E.tostring(x) for x in root.iter(f.M+'oMath')]
    section_before=[E.tostring(x) for x in root.iter(W+'sectPr')]
    targets=[]
    for lo,hi in manifest['ranges']:
        targets.extend(list(b)[position(b,lo):position(b,hi)])
    old_depth={};old_starts=set();protected_division_tables=0;protected_division_pids=set();protected_table_keys=set()
    for t in targets:
        if t.tag!=W+'tbl' or f.cap(t) not in CAPS:continue
        if protected_qabli and f.cap(t)=='QabliFitch':continue
        if protected_propositions and f.cap(t)=='MainFitchContinuous':continue
        nested_tables=[nt for nt in t.iter(W+'tbl') if nt is not t]
        nested_caps={f.cap(nt) for nt in nested_tables}
        ambiguous_rows=any(
            len([p for p in tr.findall(W+'tc')[-1].iter(W+'p') if p.get(P)]) != 1
            for tr in t.findall(W+'tr') if tr.findall(W+'tc')
        )
        if (nested_caps & PROTECTED_DIV_CAPS) or nested_tables or ambiguous_rows:
            protected_division_tables+=1
            protected_table_keys.add(table_pid_key(t))
            protected_division_pids.update(p.get(P) for p in t.iter(W+'p') if p.get(P))
            continue
        qab=f.cap(t)=='QabliFitch';i=b.index(t)
        for tr in t.findall(W+'tr'):
            cs=tr.findall(W+'tc');ps=[p for p in cs[-1].iter(W+'p') if p.get(P)]
            assert len(ps)==1,('unexpected carrier row',f.cap(t))
            p=ps[0];k=p.get(P)
            if qab:
                ns=list(cs[0].iter(W+'p'));prefix=''.join(f.txt(x) for x in ns)
                assert all(not x.get(P) for x in ns)
                assert not any(c.tag in (W+'drawing',W+'fldChar',W+'footnoteReference') for x in ns for c in x.iter())
                at=1 if p.find(W+'pPr') is not None else 0
                for n in ns:
                    for c in n:
                        if c.tag!=W+'pPr':p.insert(at,deepcopy(c));at+=1
                assert f.txt(p).startswith(prefix)
            d=len(cs)-(2 if qab else 1)
            if d>0:
                old_depth[k]=d
                if 'bottom' in edges(cs[-1]):old_starts.add(k)
            b.insert(i,p);i+=1
        b.remove(t)
    targets=[]
    for lo,hi in manifest['ranges']:
        targets.extend(list(b)[position(b,lo):position(b,hi)])
    by={p.get(P):p for p in targets if p.tag==W+'p' and p.get(P)}
    depth=dict(old_depth);starts=set(old_starts);reviewed=set();results=[];blocked=[]
    for g in manifest['groups']:
        ids=[k for k,n in g['steps']]
        missing=[k for k,n in g['steps'] if k not in by or number(by[k])!=n]
        if missing:
            blocked.append({'group':g['first'],'unit':g['unit'],'reason':'current anchors or literal numbers differ','anchors':missing})
            continue
        a,z=b.index(by[g['first']]),b.index(by[g['last']])
        actual=[p.get(P) for p in list(b)[a:z+1] if p.tag==W+'p' and number(p) is not None]
        # Never apply a stale numeric map across a changed group.
        if a>z or actual!=ids or any(x.tag!=W+'p' or (number(x) is None and f.txt(x).strip()) for x in list(b)[a:z+1]):
            blocked.append({'group':g['first'],'unit':g['unit'],'reason':'current group differs from reviewed anchor sequence','actual':actual})
            continue
        assert not reviewed.intersection(ids),g['first']
        for k,n in g['steps']:
            depth.pop(k,None);starts.discard(k);reviewed.add(k)
            active=[(a,z) for a,z in g['intervals'] if a<=n<z]
            if active:
                depth[k]=len(active)
                if any(a==n for a,z in active):starts.add(k)
        results.append({'unit':g['unit'],'first':g['first'],'last':g['last'],'steps':len(ids),'intervals':g['intervals']})
    for p in by.values():
        if number(p) is not None:
            center(p);weight(p,False)
            pr=p.find(W+'pPr')
            for e in pr.findall(W+'pBdr'):pr.remove(e)
    sec=b.find(W+'sectPr');pg=sec.find(W+'pgSz');mar=sec.find(W+'pgMar')
    width=int(pg.get(W+'w'))-int(mar.get(W+'left'))-int(mar.get(W+'right'))
    # Never wrap an ordinary direct proof; make one fixed-width carrier for each
    # contiguous run of active assumptions. Parent rails remain at fixed x.
    runs=[];g=[]
    for p in list(b):
        if p.tag==W+'p' and p.get(P) in depth:g.append(p)
        elif g:runs.append(g);g=[]
    if g:runs.append(g)
    for g in runs:
        t=f.make_grid(b,g,depth,starts,width)
        t.find(W+'tblPr/'+W+'tblCaption').set(W+'val',CAP)
        for tr,p in zip(t.findall(W+'tr'),g):
            center(p);weight(p,False)
            cs=tr.findall(W+'tc')
            # The opening horizontal rule must reach the innermost vertical
            # rail across its narrow carrier cell, rather than leave a gap.
            if p.get(P) in starts:
                f.cell_format(cs[-2],{'right','bottom'})
    seen=set()
    for t in b.findall(W+'tbl'):
        if f.cap(t)!=CAP:continue
        if table_pid_key(t) in protected_table_keys:continue
        assert all(x.get(W+'val')=='nil' for x in t.find(W+'tblPr/'+W+'tblBorders'))
        for tr in t.findall(W+'tr'):
            cs=tr.findall(W+'tc');p=cs[-1].find(W+'p');k=p.get(P)
            assert k not in seen and k in depth;seen.add(k)
            assert len(cs)-1==depth[k]
            assert p.find(W+'pPr/'+W+'jc').get(W+'val')=='center'
            for j,c in enumerate(cs):
                want=({'right'} if j<len(cs)-1 else set())|({'bottom'} if k in starts and j>=len(cs)-2 else set())
                assert edges(c)==want,(k,j,edges(c),want)
    assert seen==set(depth)
    # Independent explanatory headings: repair the exact Wasl notice anchors
    # and recognize other original notice titles in Qabli -1, without editing text.
    ids=set(manifest['notice_ids']);headings=0;bodies=0;open_notice=False
    for p in list(b):
        if p.tag!=W+'p':open_notice=False;continue
        k=p.get(P);t=f.txt(p).strip()
        if k in ids:
            h=bool(NOTICE.match(t));notice(p,h);headings+=h;bodies+=not h;continue
        if k not in by:open_notice=False;continue
        if NOTICE.match(t):
            notice(p,True);headings+=1;open_notice=True;continue
        if open_notice:
            style=p.find(W+'pPr/'+W+'pStyle')
            if number(p) is not None or (style is not None and style.get(W+'val','').startswith('Heading')) or re.match(r'^(البرهان|المسلمات|التعريفات|قبلي|الوصل|القضية)',t):
                open_notice=False
            elif t:notice(p,False);bodies+=1
    assert canonical(root)==before,'authored numbered text, anchor or paragraph order changed'
    assert [E.tostring(x) for x in root.iter(f.M+'oMath')]==math_before
    assert [E.tostring(x) for x in root.iter(W+'sectPr')]==section_before
    # Full current-document inventory. Unclassified markers are explicit open
    # work, never silently deemed roots because a previous map lacks them.
    missing_review=[];marker_review=[]
    for k,p in by.items():
        if number(p) is None:continue
        t=f.txt(p)
        if k not in reviewed:missing_review.append({'anchor':k,'number':number(p),'text':t,'existing_depth':depth.get(k,0)})
        if MARK.search(t) and (k not in reviewed or (re.search(r'فرض الخلف|فرض اختبار|فرض موقت|فرض مؤقت',t) and k not in starts)):
            marker_review.append({'anchor':k,'number':number(p),'text':t,'depth':depth.get(k,0),'opening':k in starts,'reviewed_group':k in reviewed})
    return {'source_commit':manifest['source_commit'],'qabli_exhaustive_layout_protected':protected_qabli,'proposition_exhaustive_layout_protected':protected_propositions,'protected_exhaustive_division_tables':protected_division_tables,'protected_exhaustive_division_rows':len(protected_division_pids),'protected_ambiguous_carriers':len(protected_table_keys),'reviewed_groups':results,'blocked_groups':blocked,'unreviewed_numbered_rows':missing_review,'markers_requiring_independent_classification':marker_review,'reviewed_step_count':len(reviewed),'active_scope_rows':len(depth),'assumption_openings':len(starts),'scope_depth_by_pid':depth,'scope_start_pids':sorted(starts),'notice_titles_formatted':headings,'notice_body_paragraphs_formatted':bodies,'proof_text_and_anchors_preserved':True,'structural_geometry_verified':True,'scope_map_verified':False,'visual_approval':False,'status':'corrective patch; full independent semantic and page-image review remains open'}
def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    m=json.loads((ROOT/'review/early-fitch-repair.json').read_text())
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read('word/document.xml'));report=run(root,m)
        xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(a.output,'w') as out:
            out.comment=z.comment
            for info in z.infolist():out.writestr(copy(info),xml if info.filename=='word/document.xml' else z.read(info.filename))
        with ZipFile(a.output) as out:
            assert out.testzip() is None
            assert all(z.read(k)==out.read(k) for k in z.namelist() if k!='word/document.xml')
            assert canonical(E.fromstring(out.read('word/document.xml')))==canonical(E.fromstring(z.read('word/document.xml')))
    report['sha256']=hashlib.sha256(a.output.read_bytes()).hexdigest()
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print({k:len(v) if isinstance(v,list) else v for k,v in report.items() if k!='scope_depth_by_pid'})
if __name__=='__main__':main()
