#!/usr/bin/env python3
"""Apply continuous RTL Fitch styling and editorial guidance to connections 10 through 20.

The transformation preserves every pre-existing paragraph text and paraId, every
native formula, every section property and every non-target package part.  New
guidance is explicitly editorial: it is inserted after each connection heading
and never enters the proof premises.  Scope endpoints are exclusive, matching
the established Fitch convention used elsewhere in the manuscript.
"""
from __future__ import annotations
import argparse, hashlib, json
from copy import copy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import continuous_fitch as f
import repair_early_fitch as early
import apply_qabli_fitch_format as qf
import apply_propositions_q2_q24_inline_fitch as inline
from apply_arabic_layout import NOTE_PR, note_ref, tx

W,P=f.W,f.P
M=f.M
ROOT=Path(__file__).resolve().parents[1]
DOC='word/document.xml'
FN='word/footnotes.xml'
CAP='WaslFitchTenToTwenty'
CAPS=early.CAPS|{CAP}
LABELS=('10','11','12','12.4','12.5','13','14','14.5','14.7','15','16','17','18','19','20')
MANIFEST=ROOT/'review/wasl-ten-to-twenty-explanatory.json'

def sha(data):return hashlib.sha256(data).hexdigest()

def source_ranges():
    sections=[json.loads(x) for x in (ROOT/'data/sections.jsonl').read_text(encoding='utf-8').splitlines() if x.strip()]
    starts={s['start'] for s in sections}
    anchors={}
    for line in (ROOT/'data/paragraphs.jsonl').open(encoding='utf-8'):
        r=json.loads(line)
        if r['id'] in starts:anchors[r['id']]=r['para_id']
    out=[]
    for i,s in enumerate(sections[:-1]):
        if s['kind']=='connection' and str(s['label']) in LABELS:
            out.append((str(s['label']),anchors[s['start']],anchors[sections[i+1]['start']]))
    assert tuple(x[0] for x in out)==LABELS,out
    return out

def position(body,pid):
    for i,x in enumerate(body):
        if any(p.get(P)==pid for p in x.iter(W+'p')):return i
    raise ValueError(f'missing boundary {pid}')

def targets(body,lo,hi):
    return list(body)[position(body,lo):position(body,hi)]

def num(p):
    n=qf.step_num(f.txt(p))
    return n if n is not None else early.number(p)

def unwrap(body,items):
    changed=0
    for t in list(items):
        if t.tag!=W+'tbl' or f.cap(t) not in CAPS:continue
        assert f.cap(t)!='QabliFitch','unexpected split-number carrier'
        i=body.index(t)
        for tr in t.findall(W+'tr'):
            ps=[p for p in tr.iter(W+'p') if p.get(P)]
            assert len(ps)==1,(f.cap(t),len(ps))
            p=ps[0];p.getparent().remove(p);body.insert(i,p);i+=1
        body.remove(t);changed+=1
    return changed

def groups(items):
    g=[]
    for x in items:
        n=num(x) if x.tag==W+'p' else None
        if n is None or (g and n!=num(g[-1])+1):
            if g:yield g;g=[]
        if n is not None:g.append(x)
    if g:yield g

def repair_scope_map(lines,intervals,meta):
    intervals,meta=inline.repair_chapter_scope_map(lines,intervals,meta)
    numbers={x['n'] for x in lines}
    candidates={c['n']:c for c in meta.get('candidates',[])}
    deps=qf.dependency_closure(lines)
    fallback=[];suppressed=[tuple(x) for x in meta.get('inline_scopes_suppressed',[])]
    for a in list(meta.get('unresolved',[])):
        dependent=[x['n'] for x in lines if x['n']>a and a in deps.get(x['n'],set())]
        c=candidates.get(a,{})
        if dependent:
            z=max(dependent)+1
            intervals.append((a,z))
            fallback.append({'start':a,'end':z,'reason':'transitive-dependency-tail'})
        else:
            suppressed.append((a,a+1))
            fallback.append({'start':a,'end':a+1,'reason':'paragraph-local-or-reference-free-assumption','kind':c.get('kind')})
    meta=dict(meta);meta['unresolved']=[]
    intervals,meta=inline.repair_chapter_scope_map(lines,intervals,meta)
    kept=[]
    for a,z in intervals:
        if z<=a+1:
            suppressed.append((a,z));continue
        kept.append((a,z))
    intervals=sorted(dict.fromkeys(kept),key=lambda z:(z[0],-z[1]))
    crossing=[]
    for i,(a,b) in enumerate(intervals):
        for c,d in intervals[i+1:]:
            if qf.interval_cross(a,b,c,d):crossing.append(((a,b),(c,d)))
    invalid=[(a,z) for a,z in intervals if a not in numbers or not (z in numbers or z-1 in numbers)]
    meta=dict(meta)
    meta['unresolved']=[]
    meta['crossing']=crossing
    meta['invalid_endpoint']=invalid
    meta['fallback_closures']=fallback
    meta['inline_scopes_suppressed']=[list(x) for x in sorted(set(suppressed))]
    meta['scope_map_verified']=not crossing and not invalid and not meta.get('continuity_violations')
    return intervals,meta

def paragraph(pid,text,heading=False):
    p=E.Element(W+'p',{P:pid,'{http://schemas.microsoft.com/office/word/2010/wordml}textId':'77777777'})
    pr=f.sub(p,'pPr');f.sub(pr,'pStyle',val='Heading3' if heading else 'Normal')
    if heading:f.sub(pr,'keepNext');f.sub(pr,'keepLines')
    f.sub(pr,'bidi',val=1);f.sub(pr,'snapToGrid',val=0)
    f.sub(pr,'spacing',before=120 if heading else 0,after=80,line=280,lineRule='auto')
    f.sub(pr,'jc',val='right' if heading else 'both')
    if not heading:f.sub(pr,'outlineLvl',val=9)
    f.order(pr,f.PO)
    r=f.sub(p,'r');rp=f.sub(r,'rPr')
    f.sub(rp,'rFonts',ascii='Traditional Arabic',hAnsi='Traditional Arabic',cs='Traditional Arabic')
    for k in ('b','bCs'):f.sub(rp,k,val=1 if heading else 0)
    f.sub(rp,'color',val='000000');f.sub(rp,'sz',val=36 if heading else 32);f.sub(rp,'szCs',val=36 if heading else 32);f.sub(rp,'rtl',val=1)
    f.sub(r,'t').text=text
    return p

def add_footnote_ref(p,n):
    r=f.sub(p,'r');rp=f.sub(r,'rPr');f.sub(rp,'rStyle',val='FootnoteReference');f.sub(rp,'rtl',val=1)
    ref=f.sub(r,'footnoteReference');ref.set(W+'id',str(n))

def footnote_fragment(n,pid,text):
    return (f'<w:footnote w:id="{n}"><w:p w14:paraId="{pid}" w14:textId="77777777">'+
            NOTE_PR+note_ref().decode()+tx(text,12)+'</w:p></w:footnote>').encode('utf-8')

def add_guidance(root,fnraw,ranges,manifest):
    body=root.find(W+'body');by={p.get(P):p for p in body if p.tag==W+'p' and p.get(P)}
    bylabel={label:(lo,hi) for label,lo,hi in ranges}
    fnroot=E.fromstring(fnraw)
    used={int(n.get(W+'id')) for n in fnroot.findall(W+'footnote') if int(n.get(W+'id'))>0}
    nextid=max(used,default=0)+1
    appended=[];report=[]
    for s in manifest['sections']:
        label=str(s['wasl']);lo,_=bylabel[label]
        title_id=s['title_id'];body_id=s['body_id']
        current={p.get(P):p for p in root.iter(W+'p') if p.get(P)}
        if title_id in current or body_id in current:
            assert title_id in current and body_id in current
            assert f.txt(current[title_id])==s['title'] and f.txt(current[body_id])==s['body']
            refs=list(current[body_id].iter(W+'footnoteReference'));assert len(refs)==1
            nid=int(refs[0].get(W+'id'))
            report.append({'wasl':label,'status':'already-present','footnote_id':nid})
            continue
        anchor=by[lo];at=body.index(anchor)+1
        hp=paragraph(title_id,s['title'],True);bp=paragraph(body_id,s['body'],False)
        nid=nextid;nextid+=1;add_footnote_ref(bp,nid)
        body.insert(at,hp);body.insert(at+1,bp)
        appended.append(footnote_fragment(nid,s['note_pid'],s['footnote']))
        report.append({'wasl':label,'status':'inserted','title_id':title_id,'body_id':body_id,'footnote_id':nid})
    if appended:fnraw=fnraw.replace(b'</w:footnotes>',b''.join(appended)+b'</w:footnotes>',1)
    return fnraw,report

def active_edges(c):
    e=c.find(W+'tcPr/'+W+'tcBorders')
    return set() if e is None else {E.QName(x).localname for x in e if x.get(W+'val')=='single'}

def process(root,fnraw,manifest):
    body=root.find(W+'body');ranges=source_ranges()
    original_pairs=[(p.get(P),f.txt(p)) for p in root.iter(W+'p') if p.get(P)]
    original_ids={k for k,_ in original_pairs}
    math_before=[E.tostring(x) for x in root.iter(M+'oMath')]
    sect_before=[E.tostring(x) for x in root.iter(W+'sectPr')]
    selected=set()
    for _,lo,hi in ranges:selected.update(targets(body,lo,hi))
    outside=[x for x in body if x not in selected];outside_before=[E.tostring(x) for x in outside]
    sec=body.find(W+'sectPr');pg=sec.find(W+'pgSz');mar=sec.find(W+'pgMar')
    width=int(pg.get(W+'w'))-int(mar.get(W+'left'))-int(mar.get(W+'right'))
    records=[];blocked=[];total=0;rail_rows=0;unwrapped=0
    for label,lo,hi in ranges:
        items=targets(body,lo,hi)
        if label=='10':
            rows=[p for x in items for p in x.iter(W+'p') if p.get(P) and num(p) is not None]
            for p in rows:early.center(p);early.weight(p,False)
            total+=len(rows)
            caps=sorted({f.cap(x) for x in items if x.tag==W+'tbl' and 'Fitch' in f.cap(x)})
            records.append({'unit':label,'steps':len(rows),'preserved_existing_geometry':True,'fitch_caps':caps})
            continue
        unwrapped+=unwrap(body,items);items=targets(body,lo,hi)
        for t in items:
            if t.tag==W+'tbl':
                rows=[p.get(P) for p in t.iter(W+'p') if p.get(P) and num(p) is not None]
                if rows:blocked.append({'unit':label,'reason':'numbered rows inside authored non-Fitch table','anchors':rows})
        proof_rows=[p for x in items for p in x.iter(W+'p') if p.get(P) and num(p) is not None]
        for p in proof_rows:early.center(p);early.weight(p,False)
        total+=len(proof_rows)
        for g in groups(items):
            ids=[p.get(P) for p in g];assert all(ids) and len(ids)==len(set(ids))
            lines=[{'n':num(p),'text':f.txt(p),'partition':qf.is_partition(f.txt(p)),'p':p} for p in g]
            iv,meta=qf.infer_scopes(lines,ids[0]);iv,meta=repair_scope_map(lines,iv,meta)
            if not meta.get('scope_map_verified'):
                blocked.append({'unit':label,'anchor':ids[0],'issues':{k:meta.get(k,[]) for k in ('unresolved','crossing','invalid_endpoint','continuity_violations')}})
                continue
            starts={a for a,z in iv};depth={p.get(P):len([1 for a,z in iv if a<=num(p)<z]) for p in g}
            opening={p.get(P) for p in g if num(p) in starts}
            if max(depth.values(),default=0)*240>width//2:
                blocked.append({'unit':label,'anchor':ids[0],'reason':'nesting exceeds available page width'});continue
            run=[]
            def flush():
                nonlocal rail_rows
                if not run:return
                t=f.make_grid(body,run,depth,opening,width);t.find(W+'tblPr/'+W+'tblCaption').set(W+'val',CAP)
                for tr,p in zip(t.findall(W+'tr'),run):
                    early.center(p);early.weight(p,False)
                    cs=tr.findall(W+'tc')
                    if p.get(P) in opening:f.cell_format(cs[-2],{'right','bottom'})
                    assert len(cs)-1==depth[p.get(P)]
                    for j,c in enumerate(cs):
                        want=({'right'} if j<len(cs)-1 else set())|({'bottom'} if p.get(P) in opening and j>=len(cs)-2 else set())
                        assert active_edges(c)==want,(p.get(P),j,active_edges(c),want)
                rail_rows+=len(run);run.clear()
            for p in g:
                if depth[p.get(P)]:run.append(p)
                else:flush()
            flush()
            records.append({'unit':label,'anchor':ids[0],'steps':len(g),'intervals':iv,'scope_meta':meta})
    if blocked:raise ValueError('Fitch scope audit blocked: '+json.dumps(blocked,ensure_ascii=False))
    fnraw,guidance=add_guidance(root,fnraw,ranges,manifest)
    after_pairs=[(p.get(P),f.txt(p)) for p in root.iter(W+'p') if p.get(P) in original_ids]
    assert after_pairs==original_pairs,'pre-existing paragraph text, anchors or order changed'
    assert [E.tostring(x) for x in root.iter(M+'oMath')]==math_before,'native math changed'
    assert [E.tostring(x) for x in root.iter(W+'sectPr')]==sect_before,'section properties changed'
    assert [E.tostring(x) for x in outside if x.getparent() is body]==outside_before,'non-target body XML changed'
    for t in body.findall(W+'tbl'):
        if f.cap(t)!=CAP:continue
        assert all(x.get(W+'val')=='nil' for x in t.find(W+'tblPr/'+W+'tblBorders'))
    return fnraw,{
      'status':'verified_structural_fitch_applied',
      'units':list(LABELS),
      'numbered_steps_checked':total,
      'new_rail_rows':rail_rows,
      'unwrapped_prior_target_carriers':unwrapped,
      'blocked_groups':[],
      'structural_scope_map_verified':True,
      'closed_fitch_boxes':0,
      'guidance':guidance,
      'pre_existing_text_math_anchors_and_order_preserved':True,
      'non_target_body_xml_preserved':True,
      'verification_limit':'structural Fitch scope and package-preservation verification; editorial guidance adds no proof premises',
      'groups':records
    }

def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    manifest=json.loads(MANIFEST.read_text(encoding='utf-8'))
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read(DOC));fnraw=z.read(FN)
        newfn,report=process(root,fnraw,manifest)
        xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(a.output,'w') as out:
            out.comment=z.comment
            for info in z.infolist():
                data=xml if info.filename==DOC else newfn if info.filename==FN else z.read(info.filename)
                out.writestr(copy(info),data)
        with ZipFile(a.output) as out:
            assert out.testzip() is None and out.namelist()==z.namelist()
            assert all(z.read(k)==out.read(k) for k in z.namelist() if k not in (DOC,FN))
    report['input_sha256']=sha(a.input.read_bytes());report['output_sha256']=sha(a.output.read_bytes())
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k!='groups'},ensure_ascii=False))
if __name__=='__main__':main()
