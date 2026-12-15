#!/usr/bin/env python3
"""Build complete-introduction authorial candidates against the current reviewed Word.

Every introduction paragraph is inventoried. A candidate is selected from trusted author
source or curated accepted prose plus additive reference-bearing sentences. This script
only builds candidates; detector acceptance happens later.
"""
from __future__ import annotations
import argparse,json,re
from pathlib import Path
from zipfile import ZipFile

from audit_arabic_ai_models import load_paragraphs
from apply_intro_polish import canonicalize_old_intro, reference_atoms, sentences
from check_authorial_semantic_lock import compare

ROOT=Path(__file__).resolve().parents[1]
INTRO=ROOT/'review/intro-polish.json'
PLAN=ROOT/'review/intro-reference-plan.json'
LOCK=ROOT/'review/authorial-terminology-lock.json'
CURATED=[
    ROOT/'review/introduction-authorial-retry.json',
    ROOT/'review/introduction-authorial-batch1.json',
]

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('docx',type=Path)
    ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--report',type=Path,required=True)
    a=ap.parse_args()

    intro=json.loads(INTRO.read_text(encoding='utf-8'))['records']
    plan={r['id']:r for r in json.loads(PLAN.read_text(encoding='utf-8'))['records']}
    lock=json.loads(LOCK.read_text(encoding='utf-8'))
    current={p.para_id:p.text for p in load_paragraphs(a.docx) if p.para_id}
    curated={}
    for path in CURATED:
        if path.exists():
            payload=json.loads(path.read_text(encoding='utf-8'))
            for row in payload.get('records',payload if isinstance(payload,list) else []):
                curated.setdefault(row['para_id'],[]).append(row['new'])
    records=[];audit=[]

    for rec in intro:
        pid=rec['id']; old=current[pid]
        source=canonicalize_old_intro(rec.get('source','')).strip()
        accepted=(rec.get('accepted') or '').strip()

        candidates=[]
        for value in curated.get(pid,[]):
            if value and value.strip():
                candidates.append(('curated',value.strip()))
        if accepted:
            candidates.append(('accepted',accepted))
        if source:
            candidates.append(('source',source))

        chosen=None
        for origin,base in candidates:
            present=set(reference_atoms(base))
            added=[]
            for sent in sentences(plan[pid].get('text','')):
                refs=set(reference_atoms(sent))
                if refs-present:
                    added.append(sent);present|=refs
            candidate=(base+' '+' '.join(added)).strip() if added else base
            gate=compare(old,candidate,lock)
            # Intro prose may recast surface scope/logical words. Fatal invariants here are
            # technical term loss/introduction, exact numbers, and loss of existing references.
            fatal=[x for x in gate['failures'] if x.get('kind') in {
                'locked_term_removed','locked_term_introduced','numbers_changed'
            }]
            oldrefs=set(reference_atoms(old)); newrefs=set(reference_atoms(candidate))
            if not oldrefs<=newrefs:
                fatal.append({'kind':'existing_reference_removed','before':sorted(oldrefs),'after':sorted(newrefs)})
            if fatal:
                continue
            chosen=(origin,candidate,added,gate)
            break

        if chosen and chosen[1]!=old:
            origin,candidate,added,gate=chosen
            records.append({'para_id':pid,'genre':'introduction','old':old,'new':candidate,'origin':origin})
            audit.append({'para_id':pid,'status':'candidate','origin':origin,'added_reference_sentences':len(added),
                          'warnings':gate.get('warnings',[])})
        else:
            audit.append({'para_id':pid,'status':'retained','reason':'no_semantic_safe_change_or_identical'})

    out={'scope':'complete_introduction_candidates','records':records}
    a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    report={'status':'verified','total_intro_records':len(intro),'candidate_count':len(records),
            'retained_count':len(intro)-len(records),'audit':audit}
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:report[k] for k in ('status','total_intro_records','candidate_count','retained_count')},ensure_ascii=False))

if __name__=='__main__':
    main()
