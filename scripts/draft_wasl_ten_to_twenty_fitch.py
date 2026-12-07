#!/usr/bin/env python3
"""Draft a scoped Fitch extension on the current reviewed Word, never on the source."""
import argparse, hashlib, json
from copy import copy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import continuous_fitch as f
import repair_early_fitch as early
import apply_qabli_fitch_format as qf
import apply_propositions_q2_q24_inline_fitch as inline
W,P=f.W,f.P
ROOT=Path(__file__).resolve().parents[1]
CAP='WaslFitchThroughTwenty'
LABELS=('10','11','12','12.4','12.5','13','14','14.5','14.7','15','16','17','18','19','20')
CAPS=early.CAPS|{CAP}
def sha(s):return hashlib.sha256(s).hexdigest()
def source_ranges():
    sections=[json.loads(x) for x in (ROOT/'data/sections.jsonl').read_text().splitlines() if x.strip()]
    ids={s['start'] for s in sections}
    anchors={r['id']:r['para_id'] for line in (ROOT/'data/paragraphs.jsonl').open() if (r:=json.loads(line))['id'] in ids}
    result=[]
    for i,s in enumerate(sections[:-1]):
        if s['kind']=='connection' and s['label'] in LABELS:
            result.append((s['label'],anchors[s['start']],anchors[sections[i+1]['start']]))
    assert tuple(x[0] for x in result)==LABELS,result
    return result
def targets(b,lo,hi):
    return list(b)[early.position(b,lo):early.position(b,hi)]
def num(p):
    n=qf.step_num(f.txt(p))
    return n if n is not None else early.number(p)
def unwrap(b,items):
    for t in items:
        if t.tag!=W+'tbl' or f.cap(t) not in CAPS:continue
        assert f.cap(t)!='QabliFitch','unexpected split-number carrier'
        i=b.index(t)
        for tr in t.findall(W+'tr'):
            ps=[p for p in tr.iter(W+'p') if p.get(P)]
            assert len(ps)==1
            b.insert(i,ps[0]);i+=1
        b.remove(t)
def groups(items):
    g=[]
    for x in items:
        n=num(x) if x.tag==W+'p' else None
        if n is None or (g and n!=num(g[-1])+1):
            if g:yield g;g=[]
        if n is not None:g.append(x)
    if g:yield g
def process(root):
    b=root.find(W+'body');before=early.canonical(root)
    math=[E.tostring(x) for x in root.iter(f.M+'oMath')]
    sect=[E.tostring(x) for x in root.iter(W+'sectPr')]
    ranges=source_ranges()
    # Preserve the previously hand-reviewed Wasl 10 carrier and validate its inventory.
    existing=json.loads((ROOT/'review/early-fitch-repair.json').read_text())
    known={tuple(k for k,n in g['steps']):g for g in existing['groups']}
    selected=set()
    for label,lo,hi in ranges:
        selected.update(targets(b,lo,hi))
    untouched=[E.tostring(x) for x in b if x not in selected]
    results=[];blocked=[];total=0;rendered=0
    sec=b.find(W+'sectPr');pg=sec.find(W+'pgSz');mar=sec.find(W+'pgMar')
    width=int(pg.get(W+'w'))-int(mar.get(W+'left'))-int(mar.get(W+'right'))
    for label,lo,hi in ranges:
        items=targets(b,lo,hi)
        # Existing approved Wasl 10 formatting is preserved; no stale numeric mapping is reapplied.
        if label=='10':
            rows=[p for x in items for p in x.iter(W+'p') if p.get(P) and num(p) is not None]
            results.append({'unit':label,'steps':len(rows),'preserved_existing':True,'inventory':[{'pid':p.get(P),'n':num(p),'text':f.txt(p)} for p in rows]})
            total+=len(rows)
            continue
        # Analyze a copy of each carrier-free unit in the actual document.
        unwrap(b,items);items=targets(b,lo,hi)
        for t in items:
            if t.tag==W+'tbl':
                rows=[p.get(P) for p in t.iter(W+'p') if p.get(P) and num(p) is not None]
                if rows:blocked.append({'unit':label,'reason':'numbered rows in authored table require separate review','anchors':rows})
        for g in groups(items):
            ids=[p.get(P) for p in g]
            assert all(ids) and len(ids)==len(set(ids)),(label,ids)
            lines=[{'n':num(p),'text':f.txt(p),'partition':qf.is_partition(f.txt(p)),'p':p} for p in g]
            iv,meta=qf.infer_scopes(lines,ids[0])
            iv,meta=inline.repair_chapter_scope_map(lines,iv,meta)
            # Distinguish root/derived/branch/discharge/inline classifications, without claiming semantic certification.
            starts={a for a,z in iv};ends={z for a,z in iv};inline_starts={a for a,z in meta.get('inline_scopes_suppressed',[])}
            cs={c['n']:c for c in meta.get('candidates',[])}
            inventory=[]
            for p,l in zip(g,lines):
                n=l['n'];active=[(a,z) for a,z in iv if a<=n<z]
                role=('inline' if n in inline_starts else 'branch' if n in starts and cs.get(n,{}).get('kind')=='branch' else 'opening' if n in starts else 'discharge_or_synthesis' if n in ends else 'derived' if active else 'root')
                inventory.append({'pid':p.get(P),'n':n,'text':l['text'],'role_candidate':role,'active':active,'marker':n in meta.get('structural_markers',[])})
            issues={k:meta.get(k,[]) for k in ('unresolved','crossing','continuity_violations')}
            ns={l['n'] for l in lines}
            invalid=[(a,z) for a,z in iv if a not in ns or z not in ns or z-a<=1]
            if invalid:issues['invalid_endpoint']=invalid
            record={'unit':label,'anchor':ids[0],'steps':len(g),'intervals':iv,'scope_meta':meta,'inventory':inventory,'text_sha256':sha(json.dumps([(l['n'],l['text']) for l in lines],ensure_ascii=False).encode())}
            results.append(record);total+=len(g)
            if any(issues.values()):
                blocked.append({'unit':label,'anchor':ids[0],'issues':issues});continue
            depth={p.get(P):len([1 for a,z in iv if a<=num(p)<z]) for p in g}
            opening={p.get(P) for p in g if num(p) in starts}
            if max(depth.values(),default=0)*240>width//2:
                blocked.append({'unit':label,'anchor':ids[0],'reason':'nesting exceeds layout width'});continue
            for p in g:
                f.text_format(p);early.center(p);early.weight(p,False)
            run=[]
            def flush():
                nonlocal rendered
                if not run:return
                t=f.make_grid(b,run,depth,opening,width);t.find(W+'tblPr/'+W+'tblCaption').set(W+'val',CAP)
                for tr,p in zip(t.findall(W+'tr'),run):
                    early.center(p);early.weight(p,False)
                    cells=tr.findall(W+'tc')
                    if p.get(P) in opening:f.cell_format(cells[-2],{'right','bottom'})
                    assert len(cells)-1==depth[p.get(P)]
                    for j,c in enumerate(cells):
                        want=({'right'} if j<len(cells)-1 else set())|({'bottom'} if p.get(P) in opening and j>=len(cells)-2 else set())
                        assert early.edges(c)==want
                assert all(e.get(W+'val')=='nil' for e in t.find(W+'tblPr/'+W+'tblBorders'))
                rendered+=len(run);run.clear()
            for p in g:
                if depth[p.get(P)]:run.append(p)
                else:flush()
            flush()
    assert early.canonical(root)==before,'text or anchor changed'
    assert [E.tostring(x) for x in root.iter(f.M+'oMath')]==math
    assert [E.tostring(x) for x in root.iter(W+'sectPr')]==sect
    new_selected=set()
    for label,lo,hi in ranges:new_selected.update(targets(b,lo,hi))
    assert [E.tostring(x) for x in b if x not in new_selected]==untouched,'non-target XML changed'
    return {'status':'draft_pending_independent_semantic_and_visual_review','scope_map_verified':False,'units':list(LABELS),'numbered_steps_inventoried':total,'new_rail_rows':rendered,'blocked_groups':blocked,'groups':results,'text_math_anchors_and_non_target_xml_preserved':True}
def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read('word/document.xml'));report=process(root)
        with ZipFile(a.output,'w') as out:
            out.comment=z.comment
            for i in z.infolist():out.writestr(copy(i),E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True) if i.filename=='word/document.xml' else z.read(i.filename))
        with ZipFile(a.output) as out:
            assert out.testzip() is None and all(z.read(k)==out.read(k) for k in z.namelist() if k!='word/document.xml')
    report['input_sha256']=sha(a.input.read_bytes());report['output_sha256']=sha(a.output.read_bytes())
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='groups'},ensure_ascii=False))
if __name__=='__main__':main()
