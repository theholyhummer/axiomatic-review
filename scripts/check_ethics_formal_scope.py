#!/usr/bin/env python3
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
SCOPE=ROOT/'formal/scope.tsv'
SOURCE=ROOT/'formal/ZZZEthicsDerivedConnections.lean'
SPEC=ROOT/'review/ethics-connections.json'
BEGIN='# ethics-rebuild-scope-begin';END='# ethics-rebuild-scope-end'
def all_ids(row):
    out=[]
    for k,v in row.items():
        if k.endswith('_pid') and isinstance(v,str):out.append(v)
        elif k.endswith('_pids') and isinstance(v,list):out.extend(v)
    return out
def main():
    ap=argparse.ArgumentParser();ap.add_argument('ethics_report',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    data=json.loads(a.ethics_report.read_text(encoding='utf-8'));scope=SCOPE.read_text(encoding='utf-8');source=SOURCE.read_text(encoding='utf-8');spec=json.loads(SPEC.read_text(encoding='utf-8'))
    assert BEGIN in scope and END in scope
    c50_source=source.split('namespace C50',1)[1].split('end C50',1)[0]
    assert 'CenterConstitutionTheory' not in c50_source,'CenterConstitutionTheory must not return as a closure frame for C50'
    assert 'constitutive_elimination_is_not_derivable_from_source_partition' in c50_source,'missing governing C50 countermodel theorem'
    assert 'active_source_partition_allows_two_actual_judgment_centers' in c50_source,'C50 countermodel must realize two actual judgment-bearing centers'
    assert 'sample_actual_judgments_have_distinct_bearers' in c50_source,'C50 countermodel must give the judgment structure an actual bearer difference'
    assert 'full_prior_judgment_semantics_allows_active_constitutive_difference' in c50_source,'C50 countermodel must realize exact Proposition Zero judgment semantics before preserving bearer difference'
    assert 'each_sample_prior_report_realizes_full_judgment_semantics' in c50_source,'C50 witness must satisfy TruthJudgment UsesIntellect MentalPresence Appears and JudgingRelation'
    c52_source=source.split('namespace C52',1)[1].split('end C52',1)[0]
    assert 'six_named_families_do_not_exhaust_arbitrary_source_space' in c52_source,'missing C52 source-exhaustiveness independence theorem'
    assert 'neutral_system_does_not_cover_arbitrary_normative_extensions' in c52_source,'missing C52 system-completeness independence theorem'
    assert 'independent_normative_source_is_uncovered_and_derivationally_active' in c52_source,'C52 independence source must have an actual derivational effect'
    assert 'every_named_source_realizes_a_neutral_premise' in c52_source,'C52 active source model must realize every named source family'
    for name in ('religious_atom_is_bare','religious_objective_ought_is_not_bare',
                 'religious_derivation_preserves_bare','religious_formula_bare_or_not',
                 'religious_nonbare_derivation_has_break','religious_bare_success_requires_rule_break',
                 'religion_as_religion_is_not_autonomous_source'):
        assert name in c52_source,('missing local C52 religious-source theorem',name)
    assert 'namespace ReligiousSourceObligation' not in source,'religious proof must remain inside C52'
    assert not spec.get('dialectical_obligations'),('dialectical obligations must be absent')
    blockers={int(x['connection']) for x in spec.get('proof_audit_blockers',[])}
    assert blockers=={49,50,51,52},blockers
    assert spec.get('foundation_mode')=='derived_connections_from_exact_prior_steps_no_chapter_postulates_with_open_claims_49_50_51_52'
    block=scope.split(BEGIN,1)[1].split(END,1)[0]
    lines=[x for x in block.splitlines() if x.strip() and not x.startswith('#')]
    numbers=[r['connection'] for r in data['scope_rows']];assert numbers==list(range(47,55)),numbers
    assert len(lines)==4*len(numbers),len(lines)
    mapped=set();declared=set();per={n:0 for n in numbers}
    for line in lines:
        decls,pids,desc=line.split('\t');ids=pids.split()
        for x in ids:
            assert x not in mapped,('duplicate',x);mapped.add(x)
        m=re.search(r'الوصل (\d+)',desc);assert m;n=int(m.group(1));per[n]+=1
        for d in [x.strip() for x in decls.split(' and ')]:
            short=d.rsplit('.',1)[-1]
            assert re.search(rf'\b(?:theorem|def|inductive|structure|abbrev)\s+{re.escape(short)}\b',source),(n,d)
            declared.add(d)
    assert all(v==4 for v in per.values()),per
    expected=set()
    for row in data['scope_rows']:expected.update(all_ids(row))
    assert mapped==expected,(len(mapped),len(expected),sorted(expected-mapped)[:5])
    result={'status':'verified','connections':numbers,'scope_lines':len(lines),'mapped_para_ids':len(mapped),
      'declarations_checked':len(declared),'chapter_axioms':0,'semantic_basis':'original chapter claims remain governing: C49 and C51 are claim-level partial; C50 has a nonvacuous two-center model in which both centers actually bear judgment acts and the individual constitutive differentiator remains active; C52 has a nonvacuous independent normative source that actually derives objective ought outside the six named families; conditional closure frames do not discharge either root',
      'open_connections':{str(x['connection']):x['text'] for x in spec.get('proof_audit_blockers',[])},
      'doctrine_status':'two independent roots remain: C50 constitutive individuation and C52 global source/system exhaustiveness; C49 and C51 are dependent claim-level partials; the religious-source theorem is proved locally inside C52 from its own definitions and structural induction and does not close the separate global C52 exhaustiveness frontier'}
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':main()
