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
    religious_source=source.split('namespace ReligiousSourceObligation',1)[1].split('end ReligiousSourceObligation',1)[0]
    for name in ('religious_route_classification_total','no_objective_ought_from_bare_religious_material',
                 'successful_religious_argument_has_normative_input','religious_derivation_requires_rule_break',
                 'no_autonomous_religious_normative_source'):
        assert name in religious_source,('missing religious-source theorem',name)
    assert spec.get('religious_source_obligation_status')=='obligation_14_proved_without_closing_c52_global_source_exhaustiveness'
    blockers={int(x['connection']) for x in spec.get('proof_audit_blockers',[])}
    assert blockers=={49,50,51,52},blockers
    assert spec.get('foundation_mode')=='derived_connections_from_exact_prior_steps_no_chapter_postulates_with_open_claims_49_50_51_52'
    block=scope.split(BEGIN,1)[1].split(END,1)[0]
    lines=[x for x in block.splitlines() if x.strip() and not x.startswith('#')]
    numbers=[r['connection'] for r in data['scope_rows']];assert numbers==list(range(47,55)),numbers
    obligation_numbers=[r['obligation'] for r in data.get('obligation_scope_rows',[])]
    assert obligation_numbers==[14],obligation_numbers
    assert len(lines)==4*(len(numbers)+len(obligation_numbers)),len(lines)
    mapped=set();declared=set()
    per={**{f'connection:{n}':0 for n in numbers},**{f'obligation:{n}':0 for n in obligation_numbers}}
    for line in lines:
        decls,pids,desc=line.split('\t');ids=pids.split()
        for x in ids:
            assert x not in mapped,('duplicate',x);mapped.add(x)
        m_conn=re.search(r'الوصل (\d+)',desc)
        m_ob=re.search(r'الإلزام (\d+)',desc)
        assert bool(m_conn) != bool(m_ob),(desc,m_conn,m_ob)
        key=f"connection:{int(m_conn.group(1))}" if m_conn else f"obligation:{int(m_ob.group(1))}"
        assert key in per,(key,desc);per[key]+=1
        for d in [x.strip() for x in decls.split(' and ')]:
            short=d.rsplit('.',1)[-1]
            assert re.search(rf'\b(?:theorem|def|inductive|structure)\s+{re.escape(short)}\b',source),(key,d)
            declared.add(d)
    assert all(v==4 for v in per.values()),per
    expected=set()
    for row in data['scope_rows']+data.get('obligation_scope_rows',[]):expected.update(all_ids(row))
    assert mapped==expected,(len(mapped),len(expected),sorted(expected-mapped)[:5])
    result={'status':'verified','connections':numbers,'dialectical_obligations':obligation_numbers,'scope_lines':len(lines),'mapped_para_ids':len(mapped),
      'declarations_checked':len(declared),'chapter_axioms':0,'semantic_basis':'original chapter claims remain governing: C49 and C51 are claim-level partial; C50 has a nonvacuous two-center model in which both centers actually bear judgment acts and the individual constitutive differentiator remains active; C52 has a nonvacuous independent normative source that actually derives objective ought outside the six named families; conditional closure frames do not discharge either root',
      'open_connections':{str(x['connection']):x['text'] for x in spec.get('proof_audit_blockers',[])},
      'doctrine_status':'two independent roots remain: C50 constitutive individuation and C52 global source/system exhaustiveness; C49 and C51 are dependent claim-level partials; obligation 14 separately proves that bare religious routes cannot autonomously generate objective ought and does not close C52'}
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':main()
