#!/usr/bin/env python3
"""Restore the complete introduction to the author's source voice while retaining approved reference additions."""
from __future__ import annotations
import argparse,json,re
from copy import copy
from pathlib import Path
from zipfile import ZipFile
from xml.sax.saxutils import escape
from xml.etree import ElementTree as ET

from apply_explanatory_sections import pars,plain,splice,DOC,W
from apply_verified_edits import source_paragraphs
from apply_intro_polish import canonicalize_old_intro, reference_atoms, sentences
from check_authorial_semantic_lock import compare

ROOT=Path(__file__).resolve().parents[1]
LOCK=ROOT/'review/authorial-terminology-lock.json'
INTRO=ROOT/'review/intro-polish.json'
PLAN=ROOT/'review/intro-reference-plan.json'

def compact(s): return re.sub(r'\s+','',s or '')

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--report',type=Path,required=True)
    ap.add_argument('--patches',type=Path,required=True)
    ap.add_argument('--selection',type=Path)
    a=ap.parse_args()

    selected=None
    if a.selection:
        raw=json.loads(a.selection.read_text(encoding='utf-8'))
        selected=set(raw.get('accepted_para_ids',raw if isinstance(raw,list) else []))

    payload=json.loads(INTRO.read_text(encoding='utf-8'))
    records=payload['records']
    plan=json.loads(PLAN.read_text(encoding='utf-8'))
    plan_by={r['id']:r for r in plan['records']}
    assert {r['id'] for r in records}==set(plan_by)
    lock=json.loads(LOCK.read_text(encoding='utf-8'))

    with ZipFile(a.input) as z: old=z.read(DOC)
    root,prior=pars(old)
    ids={r['id'] for r in records}
    assert ids<=set(prior),ids-set(prior)
    loc=source_paragraphs(old,ids)

    changes=[];expected={};out_records=[];choices=[];skipped=[]
    math='{http://schemas.openxmlformats.org/officeDocument/2006/math}'

    for rec in records:
        pid=rec['id'];p=prior[pid];current=plain(p)
        source=canonicalize_old_intro(rec.get('source',''))
        accepted=(rec.get('accepted') or '').strip()
        choice='source'
        base=source
        if accepted:
            gate=compare(source,accepted,lock)
            if gate['ok']:
                base=accepted
                choice='accepted'
        present=set(reference_atoms(base))
        added=[]
        for sent in sentences(plan_by[pid].get('text','')):
            refs=set(reference_atoms(sent))
            missing=refs-present
            if missing:
                added.append(sent)
                present|=refs
        target=(base+' '+' '.join(added)).strip() if added else base.strip()
        # Source technical vocabulary and source references must survive. Additions may add approved references.
        gate=compare(source,target,lock)
        fatal=[x for x in gate['failures'] if x.get('kind') in {'locked_term_removed','references_changed','numbers_changed','hard_logical_markers_changed'}]
        # references_changed is allowed only when every source reference remains and the difference is additive from the frozen plan.
        if fatal:
            src_refs=set(reference_atoms(source)); dst_refs=set(reference_atoms(target))
            fatal=[x for x in fatal if x.get('kind')!='references_changed']
            if not src_refs<=dst_refs:
                fatal.append({'kind':'source_reference_removed','before':sorted(src_refs),'after':sorted(dst_refs)})
        if fatal:
            # Fall back to canonical source plus additive reference-bearing plan sentences.
            base=source;choice='source'
            present=set(reference_atoms(base));added=[]
            for sent in sentences(plan_by[pid].get('text','')):
                refs=set(reference_atoms(sent))
                if refs-set(present):
                    added.append(sent);present|=refs
            target=(base+' '+' '.join(added)).strip() if added else base.strip()

        is_selected=(selected is None or pid in selected)
        # A source-voice candidate may not erase later technical corrections already
        # present in the reviewed manuscript. Preserve current locked terms and
        # references, and reject hard logical-force drift before detector selection.
        current_gate=compare(current,target,lock)
        current_refs=set(reference_atoms(current)); target_refs=set(reference_atoms(target))
        current_fatal=[
            x for x in current_gate['failures']
            if x.get('kind') in {'locked_term_removed','hard_logical_markers_changed'}
        ]
        if not current_refs<=target_refs:
            current_fatal.append({'kind':'current_reference_removed',
                                  'before':sorted(current_refs),'after':sorted(target_refs)})
        if current_fatal:
            is_selected=False
            choice='current-preserved'
        choices.append({'para_id':pid,'choice':choice,'added_reference_sentences':len(added),
                        'selected':is_selected,'current_fatal':current_fatal})
        if not is_selected:
            expected[pid]=current
            continue
        if current==target:
            expected[pid]=target
            continue
        if list(p.iter(math+'oMath')) or list(p.iter(W+'fldChar')) or list(p.iter(W+'instrText')):
            skipped.append({'para_id':pid,'reason':'math_or_field'})
            continue
        spans=loc[pid].runs
        vals=[ET.fromstring(b'<t>'+old[x:y]+b'</t>').text or '' for x,y in spans]
        if compact(''.join(vals))!=compact(current) or not any(vals):
            skipped.append({'para_id':pid,'reason':'complex_text_runs'})
            continue
        first=next(i for i,v in enumerate(vals) if v)
        for i,(x,y) in enumerate(spans):
            v=target if i==first else ''
            if vals[i]!=v: changes.append((x,y,escape(v).encode('utf-8')))
        expected[pid]=target
        out_records.append({'para_id':pid,'genre':'introduction','old':current,'new':target})

    new=splice(old,changes);rr,ps=pars(new)
    assert list(ps)==list(prior)
    assert all(plain(ps[k])==v for k,v in expected.items())
    for tag in (math+'oMath',W+'footnoteReference',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
        assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)],tag

    a.output.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(a.input) as z,ZipFile(a.output,'w') as out:
        out.comment=z.comment
        for item in z.infolist(): out.writestr(copy(item),new if item.filename==DOC else z.read(item.filename))
    with ZipFile(a.output) as z: assert z.testzip() is None

    patch={'scope':'complete_introduction_authorial','records':out_records}
    a.patches.parent.mkdir(parents=True,exist_ok=True)
    a.patches.write_text(json.dumps(patch,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    report={'status':'verified','total_intro_records':len(records),'rewritten':len(out_records),
            'unchanged':len(expected)-len(out_records),'skipped':skipped,'choices':choices,
            'selected_records':len(selected) if selected is not None else None,
            'policy':'canonical author source first; curated accepted text only when semantic lock passes; missing reference-bearing plan sentences may be appended; optional detector allowlist limits application without changing candidate semantics'}
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:report[k] for k in ('status','total_intro_records','rewritten','unchanged')},ensure_ascii=False))
    if skipped:
        print(json.dumps({'skipped':skipped},ensure_ascii=False))
        raise SystemExit(3)

if __name__=='__main__':
    main()
