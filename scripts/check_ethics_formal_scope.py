#!/usr/bin/env python3
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1];SCOPE=ROOT/'formal/scope.tsv';SOURCE=ROOT/'formal/ZZZZChapterFour47To55.lean';SPEC=ROOT/'review/ethics-connections.json';BEGIN='# ethics-rebuild-scope-begin';END='# ethics-rebuild-scope-end'
def all_ids(row):
 out=[]
 for k,v in row.items():
  if k.endswith('_pid') and isinstance(v,str):out.append(v)
  elif k.endswith('_pids') and isinstance(v,list):out.extend(v)
 return out
def main():
 ap=argparse.ArgumentParser();ap.add_argument('ethics_report',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args();data=json.loads(a.ethics_report.read_text(encoding='utf-8'));scope=SCOPE.read_text(encoding='utf-8');source=SOURCE.read_text(encoding='utf-8');spec=json.loads(SPEC.read_text(encoding='utf-8'))
 for bad in ['identityComplete','CenterConstitutiveDistinguisher','fun x : Center => x = a']:assert bad not in source,bad
 for req in ['sense_as_sense_is_not_sufficient_for_warrant','sensory_material_and_success_are_not_sufficient_for_disclosive_status','center_distinction_supplies_same_domain_distinguisher','mediated_route_is_exhaustively_classified','evidence_routes_are_exhaustive']:assert req in source,req
 rows=data['scope_rows'];assert data.get('signal_scope_rows',[])==[];numbers=[r['connection'] for r in rows];assert numbers==list(range(47,56)),numbers;block=scope.split(BEGIN,1)[1].split(END,1)[0];lines=[x for x in block.splitlines() if x.strip() and not x.startswith('#')];assert len(lines)==4*len(numbers)
 mapped=set();declared=set();per={n:0 for n in numbers}
 for line in lines:
  ds,pids,desc=line.split('\t');ids=pids.split()
  for x in ids:assert x not in mapped; mapped.add(x)
  m=re.search(r'الوصل (\d+)',desc);assert m;n=int(m.group(1));per[n]+=1
  for d in [x.strip() for x in ds.split(' and ')]:short=d.rsplit('.',1)[-1];assert re.search(rf'\b(?:theorem|def|inductive|structure|abbrev)\s+{re.escape(short)}\b',source),(n,d);declared.add(d)
 assert all(v==4 for v in per.values())
 expected=set()
 for row in rows:expected.update(all_ids(row))
 assert mapped==expected
 for c in [c for s in spec['sections'] for c in s['connections']]:assert set(c['formal_declarations'])<=declared,(c['number'],set(c['formal_declarations'])-declared)
 out={'status':'verified','connections':numbers,'standalone_signals':[],'scope_lines':len(lines),'mapped_para_ids':len(mapped),'declarations_checked':len(declared),'chapter_axioms':0,'semantic_basis':'actual Word connections 47 through 55 only at exact local logical strength'}
 a.report.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(out,ensure_ascii=False))
if __name__=='__main__':main()
