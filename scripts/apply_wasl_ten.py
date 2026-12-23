#!/usr/bin/env python3
"""Apply authored explanatory notices and continuous Fitch rails through Wasl 10.
Preserve the existing proof text, native formulas, notes, and non-target package parts.
Intervals have exclusive endpoints; root assumptions and inline branches get no rails.
"""
import argparse, hashlib, json, re
from copy import copy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import continuous_fitch as f
W,P=f.W,f.P
CAP='WaslFitchThroughTen'
PROTECTED_DIVISION_CAPTIONS={
    'QabliExhaustiveDivision','QabliDivisionConnector','QabliDivisionBranchProof',
    'PropositionExhaustiveDivision','PropositionDivisionConnector','PropositionDivisionBranchProof',
    'ContinuationExhaustiveDivision','ContinuationDivisionConnector','ContinuationDivisionBranchProof',
}
def has_protected_division_geometry(t):
    return any(f.cap(x) in PROTECTED_DIVISION_CAPTIONS for x in t.iter(W+'tbl'))
ROOT=Path(__file__).resolve().parents[1]
M=f.M
NUMBER=re.compile(r'^\s*(\d+)(?:[.)،:]\s*|\s+)(.*)',re.S)
def number(p):
    m=NUMBER.match(f.txt(p));return int(m[1]) if m else None
def center(p):
    pr=p.find(W+'pPr')
    if pr is None:pr=E.Element(W+'pPr');p.insert(0,pr)
    f.prop(pr,'bidi',val=1);f.prop(pr,'jc',val='center');f.prop(pr,'ind',left=0,right=0,firstLine=0);f.order(pr,f.PO)
def regular(p):
    for r in p.iter(W+'r'):
        if not any(x.text for x in r.iter(W+'t')):continue
        rp=r.find(W+'rPr')
        if rp is None:rp=E.Element(W+'rPr');r.insert(0,rp)
        for name in ('b','bCs'):
            for x in rp.findall(W+name):rp.remove(x)
        i=0
        while i<len(rp) and rp[i].tag in {W+'rStyle',W+'rFonts'}:i+=1
        for name in ('b','bCs'):
            x=E.Element(W+name);x.set(W+'val','0');rp.insert(i,x);i+=1
def paragraph(pid,text,heading):
    p=E.Element(W+'p',{P:pid,'{http://schemas.microsoft.com/office/word/2010/wordml}textId':'77777777'})
    pr=f.sub(p,'pPr');f.sub(pr,'pStyle',val='Heading3' if heading else 'Normal')
    if heading:f.sub(pr,'keepNext');f.sub(pr,'keepLines')
    f.sub(pr,'bidi',val=1);f.sub(pr,'snapToGrid',val=0)
    f.sub(pr,'spacing',before=100 if heading else 0,after=80,line=280,lineRule='auto');f.sub(pr,'jc',val='center')
    if not heading:f.sub(pr,'outlineLvl',val=9)
    f.order(pr,f.PO)
    r=f.sub(p,'r');rp=f.sub(r,'rPr');f.sub(rp,'rFonts',ascii='Traditional Arabic',hAnsi='Traditional Arabic',cs='Traditional Arabic')
    for k in ('b','bCs'):f.sub(rp,k,val=1 if heading else 0)
    f.sub(rp,'color',val='000000');f.sub(rp,'sz',val=36 if heading else 32);f.sub(rp,'szCs',val=36 if heading else 32);f.sub(rp,'rtl',val=1)
    f.sub(r,'t').text=text
    return p
def section_items(s):
    if s.get('selected',True) is False:
        return []
    base=int(s['id'],16)
    if 'prelude_paras' in s:
        items=[(s['id'],s['title'],True)]
        items += [(f'{base+j:08X}',v,False) for j,v in enumerate(s['prelude_paras'],1)]
        items.append((s['clarification_title_id'],s['clarification_title'],True))
        offset=1+len(s['prelude_paras'])
        items += [(f'{base+offset+j:08X}',v,False) for j,v in enumerate(s['clarification_paras'])]
        return items
    return [(s['id'],s['title'],True)]+[(f'{base+j:08X}',v,False) for j,v in enumerate(s.get('paras',[]),1)]

def reserved_notice_ids(s):
    base=int(s['id'],16)
    return {f'{base+j:08X}' for j in range(0,0x20)}

def active_edges(c):
    return {E.QName(x).localname for x in c.find(W+'tcPr/'+W+'tcBorders') if x.get(W+'val')=='single'}
def process(root,manifest):
    b=root.find(W+'body')
    # The previous scopes and Qabli/main chapter are deliberately left untouched.
    # Later exhaustive-division passes may nest proof geometry inside a Wasl
    # carrier. Those carriers are authoritative logical layout and must not be
    # flattened back into the older continuous-rail representation.
    protected_pids=set();protected_tables=0
    for t in list(b):
        if t.tag!=W+'tbl' or f.cap(t)!=CAP:continue
        if has_protected_division_geometry(t):
            protected_tables+=1
            protected_pids.update(p.get(P) for p in t.iter(W+'p') if p.get(P))
            continue
        i=b.index(t)
        for tr in t.findall(W+'tr'):
            ps=tr.findall(W+'tc')[-1].findall(W+'p')
            assert len(ps)==1 and ps[0].get(P)
            b.insert(i,ps[0]);i+=1
        b.remove(t)
    allps={p.get(P):p for p in root.iter(W+'p') if p.get(P)}
    # A standalone formatting pass may receive the published book, where
    # the original notices already have later authorial readings. Preserve
    # those blocks and the following explanations as a single boundary.
    from wasl_opening_notes import check_notes
    published = check_notes(root)
    preserved = set()
    if published:
        # An older section can target the next Wasl across a section break.
        # Use its actual heading position, not the next Wasl's anchor.
        notes = manifest['opening_explanations']
        start = b.index(allps[notes[0]['owner']])
        end = b.index(allps[notes[-1]['before']])
        for notice in manifest['sections']:
            if notice['id'] in allps and start < b.index(allps[notice['id']]) < end:
                preserved.add(notice['before'])
    reserved=set()
    for sec in manifest['sections']:
        if sec['before'] not in preserved:
            reserved.update(reserved_notice_ids(sec))
    removed_old=[]
    for p in list(b):
        if p.tag==W+'p' and p.get(P) in reserved:
            removed_old.append(p.get(P));b.remove(p)
    allps={p.get(P):p for p in root.iter(W+'p') if p.get(P)}
    new_ids=set()
    for sec in manifest['sections']:
        if sec['before'] not in preserved:
            new_ids.update(pid for pid,_,_ in section_items(sec))
    before=[x for x in f.signature(root) if x[0] not in new_ids]
    math_before=[E.tostring(x) for x in root.iter(M+'oMath')]
    sections_before=[E.tostring(x) for x in root.iter(W+'sectPr')]
    by={p.get(P):p for p in b if p.tag==W+'p' and p.get(P)}
    i0=b.index(by['5461C651']);i1=b.index(by['194501FC'])
    assert i0<i1
    # All numbered paragraphs in the new range retain their numbering, text, and RTL centering.
    proof_rows=0
    for p in list(b)[i0:i1]:
        if p.tag==W+'p' and number(p) is not None:
            center(p);regular(p);proof_rows+=1
    depth={};starts=set();groups_report=[];covered=set()
    # Read numbered proof groups in document order across nested tables.
    # A later exhaustive split may move only the middle of an older Wasl rail
    # into a nested table.  If any row of the reviewed group is now protected,
    # preserve the whole current group instead of rebuilding only its direct
    # body paragraphs and thereby tearing the logical geometry apart.
    ordered_ps=[]
    for child in b:
        if child.tag==W+'p':
            if child.get(P): ordered_ps.append(child)
        else:
            ordered_ps.extend(p for p in child.iter(W+'p') if p.get(P))
    all_by={p.get(P):p for p in ordered_ps}
    order_pos={p.get(P):i for i,p in enumerate(ordered_ps)}
    protected_scope_groups=0
    protected_scope_pids=set()
    for key,iv in manifest['scope_intervals'].items():
        p=all_by[key];oi=order_pos[key];n=number(p);fullg=[]
        assert n is not None,(key,oi)
        while oi<len(ordered_ps) and number(ordered_ps[oi])==n:
            if fullg and ordered_ps[oi].get(P) in manifest['scope_intervals']:break
            fullg.append(ordered_ps[oi]);oi+=1;n+=1
        fullns={number(q) for q in fullg}
        assert fullg and len(fullns)==len(fullg),(key,sorted(fullns))
        for a,z in iv:
            assert a in fullns and z-1 in fullns and z-a>1,(key,a,z,sorted(fullns))
            for c,d in iv:assert not(a<c<z<d),(key,a,z,c,d)
        if any(q.get(P) in protected_pids for q in fullg):
            protected_scope_groups+=1
            protected_scope_pids.update(q.get(P) for q in fullg)
            groups_report.append({'anchor':key,'first':min(fullns),'last':max(fullns),
                                  'steps':len(fullg),'intervals':iv,
                                  'preserved_by_exhaustive_division':True})
            continue
        p=by[key];i=b.index(p);n=number(p);g=[]
        assert i0<=i<i1 and n is not None,(key,i)
        while i<i1 and b[i].tag==W+'p' and number(b[i])==n:
            if g and b[i].get(P) in manifest['scope_intervals']:break
            g.append(b[i]);i+=1;n+=1
        ns={number(q) for q in g};assert g and len(ns)==len(g)
        assert not (covered & {q.get(P) for q in g});covered.update(q.get(P) for q in g)
        for a,z in iv:
            assert a in ns and z-1 in ns and z-a>1,(key,a,z,sorted(ns))
        for q in g:
            qn=number(q);k=q.get(P);active=[(a,z) for a,z in iv if a<=qn<z]
            if active:
                depth[k]=len(active)
                if any(a==qn for a,z in active):starts.add(k)
        groups_report.append({'anchor':key,'first':min(ns),'last':max(ns),'steps':len(g),'intervals':iv})
    sec=b.find(W+'sectPr');pg=sec.find(W+'pgSz');mar=sec.find(W+'pgMar')
    width=int(pg.get(W+'w'))-int(mar.get(W+'left'))-int(mar.get(W+'right'))
    groups=[];g=[]
    for p in list(b):
        if p.tag==W+'p' and p.get(P) in depth:g.append(p)
        elif g:groups.append(g);g=[]
    if g:groups.append(g)
    for g in groups:
        t=f.make_grid(b,g,depth,starts,width)
        t.find(W+'tblPr/'+W+'tblCaption').set(W+'val',CAP)
        for p in g:center(p);regular(p)
    checked=set()
    for t in b.findall(W+'tbl'):
        if f.cap(t)!=CAP:continue
        if has_protected_division_geometry(t):continue
        assert all(e.get(W+'val')=='nil' for e in t.find(W+'tblPr/'+W+'tblBorders'))
        for tr in t.findall(W+'tr'):
            cs=tr.findall(W+'tc');p=cs[-1].find(W+'p');k=p.get(P)
            assert k not in checked;checked.add(k)
            assert len(cs)-1==depth[k] and p.find(W+'pPr/'+W+'jc').get(W+'val')=='center'
            for j,c in enumerate(cs):
                want=({'right'} if j<len(cs)-1 else set())|({'bottom'} if j==len(cs)-1 and k in starts else set())
                assert active_edges(c)==want,(k,j)
    assert checked==set(depth)
    # Only insert at a boundary immediately before the following independent Wasl heading.
    inserted=[]
    by={p.get(P):p for p in b if p.tag==W+'p' and p.get(P)}
    for sec in manifest['sections']:
        items=section_items(sec)
        if not items:
            inserted.append({'wasl':sec['wasl'],'before':sec['before'],'selected':False,'paragraphs':0,'words':0,'ids':[]})
            continue
        if sec['before'] in preserved:
            items = [(key, f.txt(by[key]), h) for key, _, h in items]
        else:
            i=b.index(by[sec['before']])
            for pid,value,h in items:
                assert pid not in allps
                p=paragraph(pid,value,h);b.insert(i,p);i+=1;by[pid]=p
        prose=[value for _,value,heading in items if not heading]
        inserted.append({'wasl':sec['wasl'],'before':sec['before'],'selected':True,'title':sec['title'],'paragraphs':len(prose),'words':sum(len(t.split()) for t in prose),'ids':[pid for pid,_,_ in items]})
    if published:
        assert check_notes(root) == published
    assert [x for x in f.signature(root) if x[0] not in new_ids]==before,'authored text or anchor/order changed'
    assert [E.tostring(x) for x in root.iter(M+'oMath')]==math_before
    assert [E.tostring(x) for x in root.iter(W+'sectPr')]==sections_before
    return {'notices':inserted,'removed_old_notice_paragraphs':len(removed_old),'selected_notices':sum(bool(x.get('selected')) for x in inserted),'proof_rows_centered':proof_rows,'explicit_group_steps':len(covered),'unmapped_numbered_paragraphs':proof_rows-len(covered),'new_scope_rows':len(depth),'assumption_rules':len(starts),'max_depth':max(depth.values(),default=0),'groups':groups_report,'scope_depth_by_pid':depth,'scope_start_pids':sorted(starts),'protected_exhaustive_division_tables':protected_tables,'protected_scope_groups':protected_scope_groups,'protected_scope_rows':len(protected_scope_pids),'closed_fitch_boxes':0,'original_text_and_anchors_preserved':True,'math_and_sections_preserved':True,'verification_limit':'structural rail validation for explicit reviewed intervals while preserving later exhaustive-division geometry; no claim of a new semantic proof audit or exhaustive branch analysis'}
def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    manifest=json.loads((ROOT/'review/wasl-ten-explanatory-fitch.json').read_text(encoding='utf-8'))
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read('word/document.xml'))
        report=process(root,manifest)
        xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(a.output,'w') as out:
            out.comment=z.comment
            for info in z.infolist():out.writestr(copy(info),xml if info.filename=='word/document.xml' else z.read(info.filename))
        with ZipFile(a.output) as out:
            assert out.testzip() is None and all(z.read(k)==out.read(k) for k in z.namelist() if k!='word/document.xml')
    report['sha256']=hashlib.sha256(a.output.read_bytes()).hexdigest()
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print({k:v for k,v in report.items() if not isinstance(v,(list,dict))})
if __name__=='__main__':main()
