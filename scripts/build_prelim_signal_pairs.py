#!/usr/bin/env python3
"""Build old/new patch pairs for every changed preliminary signal/explanatory paragraph."""
from __future__ import annotations
import argparse,json
from pathlib import Path
from check_authorial_semantic_lock import compare
from apply_preliminaries_proof_signals import signal_ids
from apply_intro_polish import reference_atoms
import re

ROOT=Path(__file__).resolve().parents[1]
LOCK=ROOT/'review/authorial-terminology-lock.json'

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--report',type=Path,required=True)
    a=ap.parse_args()
    lock=json.loads(LOCK.read_text(encoding='utf-8'))
    records=[];checks=[]

    old=json.loads((ROOT/'review/preliminaries-proof-signals-baseline.json').read_text(encoding='utf-8'))
    new=json.loads((ROOT/'review/preliminaries-proof-signals.json').read_text(encoding='utf-8'))
    assert len(old['sections'])==len(new['sections'])
    for i,(o,n) in enumerate(zip(old['sections'],new['sections'])):
        assert o['before']==n['before'] and len(o['paras'])==len(n['paras'])
        pids=signal_ids(i,len(n['paras']))[1:]
        for pid,ot,nt in zip(pids,o['paras'],n['paras']):
            if ot==nt: continue
            gate=compare(ot,nt,lock)
            records.append({'para_id':pid,'genre':'signal','old':ot,'new':nt,'anchor':n['before']})
            checks.append({'para_id':pid,'kind':'proof_signal','anchor':n['before'],'ok':gate['ok'],
                           'failures':gate['failures'],'warnings':gate['warnings']})

    old=json.loads((ROOT/'review/explanatory-sections-baseline.json').read_text(encoding='utf-8'))
    new=json.loads((ROOT/'review/explanatory-sections.json').read_text(encoding='utf-8'))
    assert len(old['sections'])==len(new['sections'])
    for i,(o,n) in enumerate(zip(old['sections'],new['sections'])):
        assert o['before']==n['before'] and len(o['paras'])==len(n['paras'])
        for j,(ot,nt) in enumerate(zip(o['paras'],n['paras']),1):
            if ot==nt: continue
            pid=f'{0x76E00001+i*16+j:08X}'
            gate=compare(ot,nt,lock)
            records.append({'para_id':pid,'genre':'signal','old':ot,'new':nt,'anchor':n['before']})
            checks.append({'para_id':pid,'kind':'explanatory','anchor':n['before'],'ok':gate['ok'],
                           'failures':gate['failures'],'warnings':gate['warnings']})

    # For explanatory prose, exact counts of surface words such as لا/كل are
    # diagnostic only. Fatal differences are technical-term drift or loss/addition
    # of actual manuscript references. Citation-number multiplicity is not used
    # because the same cited range can be mentioned once in prose and once in a
    # parenthetical without changing the argument.
    fatal_kinds={'locked_term_removed','locked_term_introduced'}
    for rec,chk in zip(records,checks):
        gate_fail=[x for x in chk['failures'] if x.get('kind') in fatal_kinds]
        old_refs=set(reference_atoms(rec['old'])); new_refs=set(reference_atoms(rec['new']))
        if old_refs!=new_refs:
            gate_fail.append({'kind':'reference_set_changed','before':sorted(old_refs),'after':sorted(new_refs)})
        chk['warnings']=[*chk.get('warnings',[]),*[x for x in chk['failures'] if x.get('kind') not in fatal_kinds]]
        chk['failures']=gate_fail
        chk['ok']=not gate_fail
    failures=[x for x in checks if not x['ok']]
    payload={'scope':'preliminaries_signals_authorial','records':records}
    a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_text(json.dumps(payload,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    report={'status':'verified' if not failures else 'rejected','records':len(records),
            'semantic_failures':len(failures),'checks':checks}
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:report[k] for k in ('status','records','semantic_failures')},ensure_ascii=False))
    if failures:
        for x in failures[:50]: print(json.dumps(x,ensure_ascii=False))
        raise SystemExit(2)

if __name__=='__main__':
    main()
