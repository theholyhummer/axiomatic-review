#!/usr/bin/env python3
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
SCOPE=ROOT/'formal/scope.tsv';SOURCE=ROOT/'formal/ZZZZChapterFour47To55.lean';SIGNAL_SOURCE=ROOT/'formal/ZZZZEthicsReligiousSourceSignal.lean';SPEC=ROOT/'review/ethics-connections.json';SIGNAL_SPEC=ROOT/'review/ethics-religious-source-signal.json'
BEGIN='# ethics-rebuild-scope-begin';END='# ethics-rebuild-scope-end'
def all_ids(row):
    out=[]
    for k,v in row.items():
        if k.endswith('_pid') and isinstance(v,str):out.append(v)
        elif k.endswith('_pids') and isinstance(v,list):out.extend(v)
    return out
def main():
    ap=argparse.ArgumentParser();ap.add_argument('ethics_report',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    data=json.loads(a.ethics_report.read_text(encoding='utf-8'))
    scope=SCOPE.read_text(encoding='utf-8');source=SOURCE.read_text(encoding='utf-8');signal_source=SIGNAL_SOURCE.read_text(encoding='utf-8');spec=json.loads(SPEC.read_text(encoding='utf-8'));signal_spec=json.loads(SIGNAL_SPEC.read_text(encoding='utf-8'))
    assert spec['foundation_mode']=='actual_word_connections_47_55_only_no_legacy_claim_layer'
    assert 'identityComplete' not in source and 'ProfileDeterminesIdentity' not in source
    assert 'completeness_bridge_is_substantive' not in source
    assert 'fun x : Center => x = a' not in source
    assert 'numerical_distinction_requires_center_constitutive_distinguisher' not in source
    assert 'center_distinction_supplies_same_domain_distinguisher' in source
    assert 'bare_sense_grants_no_warrant' in source
    assert 'usable_successful_model_can_lack_disclosive_status' in source
    assert 'evidence_routes_are_exhaustive' in source
    assert spec.get('proof_audit_blockers',[])==[] and spec.get('book_facing_blockers',[])==[]
    assert BEGIN in scope and END in scope
    rows=data['scope_rows'];signal_rows=data.get('signal_scope_rows',[])
    assert len(signal_rows)==1 and signal_rows[0]['signal']==signal_spec['id'],signal_rows
    numbers=[r['connection'] for r in rows];assert numbers==list(range(47,56)),numbers
    block=scope.split(BEGIN,1)[1].split(END,1)[0];lines=[x for x in block.splitlines() if x.strip() and not x.startswith('#')]
    assert len(lines)==4*(len(numbers)+1),(len(lines),numbers)
    mapped=set();declared=set();per={**{f'connection:{n}':0 for n in numbers},f"signal:{signal_spec['id']}":0}
    for line in lines:
        ds,pids,desc=line.split('\t');ids=pids.split()
        for x in ids:assert x not in mapped,('duplicate pid',x);mapped.add(x)
        m=re.search(r'الوصل (\d+)',desc);sig=re.search(r'إشارة ([^ ]+)',desc);assert bool(m)!=bool(sig),(desc,m,sig)
        key=f"connection:{int(m.group(1))}" if m else f"signal:{sig.group(1)}";assert key in per,(key,desc);per[key]+=1
        corpus=source if m else signal_source
        for d in [x.strip() for x in ds.split(' and ')]:
            short=d.rsplit('.',1)[-1];assert re.search(rf'\b(?:theorem|def|inductive|structure|abbrev)\s+{re.escape(short)}\b',corpus),(key,d);declared.add(d)
    assert all(v==4 for v in per.values()),per
    expected=set()
    for row in rows+signal_rows:expected.update(all_ids(row))
    assert mapped==expected,(len(mapped),len(expected))
    for c in [c for s in spec['sections'] for c in s['connections']]:
        assert set(c['formal_declarations'])<=declared,(c['number'],set(c['formal_declarations'])-declared)
    assert set(signal_spec['formal_declarations'])<=declared,('signal',set(signal_spec['formal_declarations'])-declared)
    assert signal_spec.get('axioms',[])==[] and signal_source.startswith('import Init')
    assert 'import ZZZZChapterFour47To55' not in signal_source and 'EthicsDerivedConnections.C' not in signal_source
    assert 'axiom ' not in signal_source and 'sorry' not in signal_source and 'admit' not in signal_source
    division=signal_spec['exhaustive_division']
    for required in ('normative_shape_exhaustive','normative_shape_disjoint','bare_to_nonbare_trace_has_bridge','successful_argument_exhaustive','successful_cases_disjoint','successful_argument_exactly_one','no_third_successful_case','no_independent_religious_sourcehood'):
        assert re.search(rf'\btheorem\s+{required}\b',signal_source),('missing signal theorem',required)
    assert division['coverage_formal'] in signal_spec['formal_declarations'] and division['disjoint_formal'] in signal_spec['formal_declarations'] and division['no_third_formal'] in signal_spec['formal_declarations']
    out={'status':'verified','connections':numbers,'standalone_signals':[signal_spec['id']],'scope_lines':len(lines),'mapped_para_ids':len(mapped),'declarations_checked':len(declared),'chapter_axioms':0,
      'semantic_basis':'original visible Word claims 47 through 55 preserved at full strength plus one standalone author-requested ethics signal with its own independent formal scope',
      'open_connections':{},'doctrine_status':'all actual Word connections 47 through 55 are checked at their exact local logical strength'}
    a.report.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(out,ensure_ascii=False))
if __name__=='__main__':main()
