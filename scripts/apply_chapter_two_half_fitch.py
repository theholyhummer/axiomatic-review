#!/usr/bin/env python3
"""Apply RTL Fitch styling to the non-connection units of chapter 2.5.

The six authored paradox comparison tables remain tables because their parallel
layout is semantically intentional and governed by the chapter final gate. They
receive Fitch paragraph rails without changing table/cell borders. Linear proof
blocks receive a root rail plus the maximal laminar subset of verified local
subproof scopes. Parser overextensions that would create crossing scopes are
suppressed rather than rendered as false nesting and are recorded in the audit.

Connections 14.5-35 are outside the target set and must remain byte-identical.
"""
from pathlib import Path
from copy import copy
from zipfile import ZipFile
from lxml import etree as E
import argparse,hashlib,json

import apply_wasl_ten_to_twenty_fitch as base

ROOT=Path(__file__).resolve().parents[1]
CAP='ChapterTwoHalfFitch'
PARALLEL_CAP='ChapterTwoHalfParallelFitch'
MANIFEST=ROOT/'review/chapter-two-half-explanatory-fitch.json'
W,P,M=base.W,base.P,base.M
DOC,FN=base.DOC,base.FN

def key_for(section):
    kind=section['kind']
    if kind=='chapter_segment': return 'chapter:2.5'
    if kind=='paradox': return 'paradox:'+str(section['label'])
    if kind=='dialectical_appendix': return 'appendix'
    if kind=='prophecy_section': return 'prophecy'
    if kind=='dialectical_obligation': return 'obligation:'+str(section['label'])
    return None

def source_ranges():
    sections=[json.loads(x) for x in (ROOT/'data/sections.jsonl').read_text(encoding='utf-8').splitlines() if x.strip()]
    selected=[(i,s) for i,s in enumerate(sections) if str(s.get('physical_chapter'))=='2.5' and key_for(s) is not None]
    needed={s['start'] for _,s in selected}
    for i,s in selected:
        assert i+1<len(sections)
        needed.add(sections[i+1]['start'])
    anchors={}
    for line in (ROOT/'data/paragraphs.jsonl').open(encoding='utf-8'):
        r=json.loads(line)
        if r['id'] in needed: anchors[r['id']]=r['para_id']
    out=[(key_for(s),anchors[s['start']],anchors[sections[i+1]['start']]) for i,s in selected]
    expected=['chapter:2.5']+[f'paradox:{x}' for x in ('الاول','الثاني','الثالث','الرابع','الخامس','السادس')]+['appendix']+[f'obligation:{i}' for i in range(1,10)]+['prophecy']+[f'obligation:{i}' for i in range(10,14)]
    assert [x[0] for x in out]==expected,(expected,[x[0] for x in out])
    return out

def reason_priority(reason):
    if not reason:return 0
    if reason.startswith('explicit-discharge'):return 9
    if reason.startswith('contradiction-result'):return 8
    if reason.startswith('case-synthesis'):return 8
    if reason.startswith('final-synthesis'):return 7
    if reason.startswith('next-case'):return 6
    if reason.startswith('next-independent-block'):return 5
    return 3

def laminarize(lines,intervals,meta):
    intervals,meta=base.repair_scope_map(lines,intervals,meta)
    if not meta.get('crossing'):
        return intervals,meta
    reasons=meta.get('reasons',{})
    fallback={(x['start'],x['end']) for x in meta.get('fallback_closures',[])}
    ranked=sorted(set(map(tuple,intervals)),key=lambda iv=intervals:(
        1 if iv in fallback else 0,
        -reason_priority(reasons.get(iv[0],'')),
        iv[1]-iv[0],
        iv[0],
        iv[1]))
    kept=[];dropped=[]
    for iv in ranked:
        if any(base.qf.interval_cross(iv[0],iv[1],a,b) for a,b in kept):
            dropped.append(iv)
        else:
            kept.append(iv)
    kept=sorted(kept,key=lambda z:(z[0],-z[1]))
    crossing=[]
    for i,(a,b) in enumerate(kept):
        for c,d in kept[i+1:]:
            if base.qf.interval_cross(a,b,c,d):crossing.append(((a,b),(c,d)))
    assert not crossing,crossing
    meta=dict(meta)
    meta['suppressed_crossing_overextensions']=[list(x) for x in dropped]
    meta['crossing']=[]
    meta['scope_map_verified']=not meta.get('invalid_endpoint') and not meta.get('unresolved') and not meta.get('continuity_violations')
    return kept,meta

def cap_visual_depth(lines,intervals,meta,max_subdepth):
    reasons=meta.get('reasons',{})
    fallback={(x['start'],x['end']) for x in meta.get('fallback_closures',[])}
    ranked=sorted(set(map(tuple,intervals)),key=lambda iv:(
        1 if iv in fallback else 0,
        -reason_priority(reasons.get(iv[0],'')),
        iv[1]-iv[0],
        iv[0],
        iv[1]))
    nums=[x['n'] for x in lines]
    kept=[];dropped=[]
    for iv in ranked:
        test=kept+[iv]
        depth=max((sum(1 for a,b in test if a<=n<b) for n in nums),default=0)
        if depth<=max_subdepth:kept.append(iv)
        else:dropped.append(iv)
    kept=sorted(kept,key=lambda z:(z[0],-z[1]))
    meta=dict(meta)
    meta['suppressed_excess_visual_depth']=[list(x) for x in dropped]
    meta['visual_subscope_depth_cap']=max_subdepth
    return kept,meta

def set_border(container,name,val='single',sz='8',space='2'):
    x=container.find(W+name)
    if x is None:x=E.SubElement(container,W+name)
    x.set(W+'val',val);x.set(W+'sz',sz);x.set(W+'space',space);x.set(W+'color','000000')

def style_parallel_table(tbl):
    pr=tbl.find(W+'tblPr')
    if pr is None:pr=E.SubElement(tbl,W+'tblPr')
    cap=pr.find(W+'tblCaption')
    if cap is None:cap=E.SubElement(pr,W+'tblCaption')
    cap.set(W+'val',PARALLEL_CAP)
    count=0;cells=0
    for tc in tbl.iter(W+'tc'):
        rows=[p for p in tc.iter(W+'p') if p.get(P) and base.num(p) is not None]
        if not rows:continue
        cells+=1
        for i,p in enumerate(rows):
            base.early.center(p);base.early.weight(p,False)
            pp=p.find(W+'pPr')
            if pp is None:pp=E.Element(W+'pPr');p.insert(0,pp)
            b=pp.find(W+'pBdr')
            if b is None:b=E.SubElement(pp,W+'pBdr')
            set_border(b,'right')
            bot=b.find(W+'bottom')
            if i==0:
                if bot is None:bot=E.SubElement(b,W+'bottom')
                bot.set(W+'val','single');bot.set(W+'sz','8');bot.set(W+'space','2');bot.set(W+'color','000000')
            elif bot is not None:
                b.remove(bot)
            count+=1
    return count,cells

def process(root,fnraw,manifest):
    body=root.find(W+'body');ranges=source_ranges()
    original_pairs=[(p.get(P),base.f.txt(p)) for p in root.iter(W+'p') if p.get(P)]
    original_ids={k for k,_ in original_pairs}
    math_before=[E.tostring(x) for x in root.iter(M+'oMath')]
    sect_before=[E.tostring(x) for x in root.iter(W+'sectPr')]
    selected=set()
    for _,lo,hi in ranges:selected.update(base.targets(body,lo,hi))
    outside=[x for x in body if x not in selected];outside_before=[E.tostring(x) for x in outside]
    sec=body.find(W+'sectPr');pg=sec.find(W+'pgSz');mar=sec.find(W+'pgMar')
    width=int(pg.get(W+'w'))-int(mar.get(W+'left'))-int(mar.get(W+'right'))
    records=[];blocked=[];total=0;rail_rows=0;parallel_rows=0;parallel_tables=set();unwrapped=0
    for label,lo,hi in ranges:
        items=base.targets(body,lo,hi)
        # Rebuild only our generated linear Fitch carriers. Authored parallel
        # tables stay in place and receive paragraph-level Fitch rails.
        unwrapped+=base.unwrap(body,items);items=base.targets(body,lo,hi)
        for t in items:
            if t.tag!=W+'tbl':continue
            cap=base.f.cap(t)
            if cap==PARALLEL_CAP or cap not in base.CAPS:
                n,cells=style_parallel_table(t)
                if n:
                    parallel_rows+=n;parallel_tables.add(id(t))
                    records.append({'unit':label,'kind':'parallel-authored-table','numbered_rows':n,'proof_cells':cells,'table_borders_preserved':True})
        proof_rows=[x for x in items if x.tag==W+'p' and x.get(P) and base.num(x) is not None]
        for p in proof_rows:base.early.center(p);base.early.weight(p,False)
        total+=len(proof_rows)
        for g in base.groups(items):
            ids=[p.get(P) for p in g];assert all(ids) and len(ids)==len(set(ids))
            lines=[{'n':base.num(p),'text':base.f.txt(p),'partition':base.qf.is_partition(base.f.txt(p)),'p':p} for p in g]
            iv,meta=base.qf.infer_scopes(lines,ids[0]);iv,meta=laminarize(lines,iv,meta)
            if not meta.get('scope_map_verified'):
                blocked.append({'unit':label,'anchor':ids[0],'issues':{k:meta.get(k,[]) for k in ('unresolved','crossing','invalid_endpoint','continuity_violations')}})
                continue
            # Reserve one rail for the visible root and cap nested visual rails
            # to the page width. Suppressed assumptions remain explicit in text.
            max_total=max(2,(width//2)//240)
            iv,meta=cap_visual_depth(lines,iv,meta,max_total-1)
            first,last=lines[0]['n'],lines[-1]['n']
            root_iv=(first,last+1)
            iv=sorted(set(map(tuple,iv))|{root_iv},key=lambda z:(z[0],-z[1]))
            starts={a for a,z in iv}
            depth={p.get(P):len([1 for a,z in iv if a<=base.num(p)<z]) for p in g}
            opening={p.get(P) for p in g if base.num(p) in starts}
            if max(depth.values(),default=0)*240>width//2:
                blocked.append({'unit':label,'anchor':ids[0],'reason':'nesting exceeds available page width'});continue
            run=[]
            def flush():
                nonlocal rail_rows
                if not run:return
                t=base.f.make_grid(body,run,depth,opening,width)
                t.find(W+'tblPr/'+W+'tblCaption').set(W+'val',CAP)
                for tr,p in zip(t.findall(W+'tr'),run):
                    base.early.center(p);base.early.weight(p,False)
                    cs=tr.findall(W+'tc')
                    if p.get(P) in opening:base.f.cell_format(cs[-2],{'right','bottom'})
                    assert len(cs)-1==depth[p.get(P)]
                rail_rows+=len(run);run.clear()
            for p in g:
                run.append(p)
            flush()
            records.append({'unit':label,'kind':'linear-fitch','anchor':ids[0],'steps':len(g),'intervals':[list(x) for x in iv],'scope_meta':meta,'root_visual_interval':list(root_iv)})
    if blocked:raise ValueError('Fitch scope audit blocked: '+json.dumps(blocked,ensure_ascii=False))
    fnraw,guidance=base.add_guidance(root,fnraw,ranges,manifest)
    after_pairs=[(p.get(P),base.f.txt(p)) for p in root.iter(W+'p') if p.get(P) in original_ids]
    assert after_pairs==original_pairs,'pre-existing paragraph text, anchors or order changed'
    assert [E.tostring(x) for x in root.iter(M+'oMath')]==math_before,'native math changed'
    assert [E.tostring(x) for x in root.iter(W+'sectPr')]==sect_before,'section properties changed'
    assert [E.tostring(x) for x in outside if x.getparent() is body]==outside_before,'non-target body XML changed'
    return fnraw,{
      'status':'verified_structural_fitch_applied',
      'units':[x[0] for x in ranges],
      'numbered_linear_steps_checked':total,
      'linear_rail_rows':rail_rows,
      'parallel_table_numbered_rows':parallel_rows,
      'parallel_tables_styled':len(parallel_tables),
      'unwrapped_prior_target_carriers':unwrapped,
      'blocked_groups':[],
      'structural_scope_map_verified':True,
      'guidance':guidance,
      'pre_existing_text_math_anchors_and_order_preserved':True,
      'non_target_body_xml_preserved':True,
      'verification_limit':'structural Fitch rendering with authored paradox parallel tables preserved; crossing parser overextensions are suppressed and listed per group',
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
    report['input_sha256']=hashlib.sha256(a.input.read_bytes()).hexdigest()
    report['output_sha256']=hashlib.sha256(a.output.read_bytes()).hexdigest()
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k!='groups'},ensure_ascii=False))

base.CAP=CAP
base.CAPS=base.CAPS|{CAP}
base.MANIFEST=MANIFEST
base.source_ranges=source_ranges
base.process=process

if __name__=='__main__':
    main()
