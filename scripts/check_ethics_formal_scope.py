#!/usr/bin/env python3
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1];SCOPE=ROOT/'formal/scope.tsv';SOURCE=ROOT/'formal/ZZZZChapterFour47To55.lean';SIGNAL_SOURCE=ROOT/'formal/ZZZZEthicsReligiousSourceSignal.lean';SPEC=ROOT/'review/ethics-connections.json';SIGNAL_SPEC=ROOT/'review/ethics-religious-source-signal.json';BEGIN='# ethics-rebuild-scope-begin';END='# ethics-rebuild-scope-end'
def all_ids(row):
 out=[]
 for k,v in row.items():
  if k.endswith('_pid') and isinstance(v,str):out.append(v)
  elif k.endswith('_pids') and isinstance(v,list):out.extend(v)
 return out
def main():
 ap=argparse.ArgumentParser();ap.add_argument('ethics_report',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args();data=json.loads(a.ethics_report.read_text(encoding='utf-8'));scope=SCOPE.read_text(encoding='utf-8');source=SOURCE.read_text(encoding='utf-8');signal_source=SIGNAL_SOURCE.read_text(encoding='utf-8');spec=json.loads(SPEC.read_text(encoding='utf-8'));signal_spec=json.loads(SIGNAL_SPEC.read_text(encoding='utf-8'))
 for bad in ['identityComplete','CenterConstitutiveDistinguisher','fun x : Center => x = a']:assert bad not in source,bad
 for req in ['sense_as_sense_is_not_sufficient_for_warrant','sensory_datum_can_be_operationally_used_without_epistemic_warrant','sensory_operation_and_practical_success_can_lack_disclosive_status','center_distinction_supplies_same_domain_distinguisher','evidence_routes_are_exhaustive','no_judgment_is_warranted_by_sensory_role_alone','same_sensory_operation_allows_opposite_theoretical_truth','same_successful_sensory_trace_does_not_decide_theoretical_truth','realized_presence_does_not_force_numerical_otherness','actual_judgment_center_concept_does_not_force_second_bearer','actual_criterion_assessment_has_intellectual_operation','bare_sensory_operations_cannot_complete_a_criterion_assessment','direct_registration_of_actual_center_does_not_force_otherness','single_actual_bearer_has_direct_positive_evidence','no_bare_datum_can_supply_the_required_reference','every_bare_datum_and_actual_report_leave_criterion_undetermined','same_direct_actual_occurrence_allows_both_bearer_assignments','immediate_actual_occurrence_does_not_entail_other_bearer']:assert req in source,req
 rows=data['scope_rows'];signal_rows=data.get('signal_scope_rows',[]);assert len(signal_rows)==1 and signal_rows[0]['signal']==signal_spec['id'],signal_rows;numbers=[r['connection'] for r in rows];assert numbers==list(range(47,56)),numbers;block=scope.split(BEGIN,1)[1].split(END,1)[0];lines=[x for x in block.splitlines() if x.strip() and not x.startswith('#')];assert len(lines)==4*(len(numbers)+1)
 mapped=set();declared=set();per={**{f'connection:{n}':0 for n in numbers},f"signal:{signal_spec['id']}":0}
 for line in lines:
  ds,pids,desc=line.split('\t');ids=pids.split()
  for x in ids:assert x not in mapped;mapped.add(x)
  m=re.search(r'الوصل (\d+)',desc);sig=re.search(r'إشارة ([^ ]+)',desc);assert bool(m)!=bool(sig),(desc,m,sig)
  key=f"connection:{int(m.group(1))}" if m else f"signal:{sig.group(1)}";assert key in per,(key,desc);per[key]+=1
  corpus=source if m else signal_source
  for d in [x.strip() for x in ds.split(' and ')]:short=d.rsplit('.',1)[-1];assert re.search(rf'\b(?:theorem|def|inductive|structure|abbrev)\s+{re.escape(short)}\b',corpus),(key,d);declared.add(d)
 assert all(v==4 for v in per.values()),per
 expected=set()
 for row in rows+signal_rows:expected.update(all_ids(row))
 assert mapped==expected,(len(mapped),len(expected))
 for c in [c for s in spec['sections'] for c in s['connections']]:assert set(c['formal_declarations'])<=declared,(c['number'],set(c['formal_declarations'])-declared)
 assert set(signal_spec['formal_declarations'])<=declared,('signal',set(signal_spec['formal_declarations'])-declared)
 assert signal_spec.get('axioms',[])==[] and signal_source.startswith('import Init')
 assert 'import ZZZZChapterFour47To55' not in signal_source and 'EthicsDerivedConnections.C' not in signal_source
 assert 'axiom ' not in signal_source and 'sorry' not in signal_source and 'admit' not in signal_source
 division=signal_spec['exhaustive_division']
 for required in ('normative_shape_exhaustive','normative_shape_disjoint','bare_to_nonbare_trace_has_bridge','successful_argument_exhaustive','successful_cases_disjoint','successful_argument_exactly_one','no_third_successful_case','no_independent_religious_sourcehood'):
  assert re.search(rf'\btheorem\s+{required}\b',signal_source),('missing signal theorem',required)
 assert division['coverage_formal'] in signal_spec['formal_declarations'] and division['disjoint_formal'] in signal_spec['formal_declarations'] and division['no_third_formal'] in signal_spec['formal_declarations']
 out={'status':'verified','connections':numbers,'standalone_signals':[signal_spec['id']],'scope_lines':len(lines),'mapped_para_ids':len(mapped),'declarations_checked':len(declared),'chapter_axioms':0,'semantic_basis':'actual Word connections 47 through 55 at exact local strength plus one standalone ethics signal with proved exhaustive partition'}
 a.report.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(out,ensure_ascii=False))
if __name__=='__main__':main()
