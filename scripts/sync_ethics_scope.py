#!/usr/bin/env python3
from pathlib import Path
import argparse,json
ROOT=Path(__file__).resolve().parents[1]
SCOPE=ROOT/'formal/scope.tsv';BEGIN='# ethics-rebuild-scope-begin';END='# ethics-rebuild-scope-end'
def group_ids(row):
    headings=[row.get(k) for k in ['unit_pid','title_pid','prelude_heading_pid','claims_heading_pid','material_heading_pid','definition_heading_pid','proof_heading_pid','objection_heading_pid','clarification_heading_pid','notes_heading_pid']]
    headings=[x for x in headings if x]
    return {'claim_and_headings':headings+row.get('claim_pids',[]),
      'materials_and_definitions':row['prelude_pids']+row['material_pids']+row['definition_pids'],
      'proof':row['proof_pids'],'dialectic_and_guidance':row['objection_reply_pids']+row['clarification_pids']+row['note_pids']}
def main():
    ap=argparse.ArgumentParser();ap.add_argument('ethics_report',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    data=json.loads(a.ethics_report.read_text(encoding='utf-8'));rows=data['scope_rows'];signal_rows=data.get('signal_scope_rows',[])
    spec=json.loads((ROOT/'review/ethics-connections.json').read_text(encoding='utf-8'))
    numbers=[r['connection'] for r in rows];assert numbers==list(range(47,56)),numbers
    lines=[];seen=set();decls={}
    for row in rows:
        n=row['connection'];groups=group_ids(row);local=[x for ids in groups.values() for x in ids]
        assert len(local)==len(set(local));assert not (seen&set(local));seen.update(local)
        ds=row['formal_declarations'];assert ds;decls[str(n)]=ds;joined=' and '.join(ds)
        for kind,ids in groups.items():
            assert ids,(n,kind)
            lines.append(joined+'\t'+' '.join(ids)+'\t'+f'باب الأخلاق الوصل {n} — {kind}; actual Word scope 47-55; original claim strength preserved; zero chapter postulates')
    assert len(signal_rows)==1 and signal_rows[0]['signal']=='religious-sourcehood',signal_rows
    for row in signal_rows:
        ids_head=[row['title_pid'],row['axiom_heading_pid'],row['definition_heading_pid'],row['proof_heading_pid'],row['objection_heading_pid']]
        groups={'headings_and_axiom':ids_head+row['axiom_pids'],'definitions':row['definition_pids'],
          'proof':row.get('division_pids',[])+row['proof_pids'],'dialectic':row['objection_reply_pids']}
        local=[x for ids in groups.values() for x in ids];assert len(local)==len(set(local));assert not (seen&set(local));seen.update(local)
        ds=row['formal_declarations'];assert ds;decls['signal:'+row['signal']]=ds;joined=' and '.join(ds)
        for kind,ids in groups.items():
            assert ids,(row['signal'],kind)
            lines.append(joined+'\t'+' '.join(ids)+'\t'+f"باب الأخلاق إشارة {row['signal']} — {kind}; standalone exhaustive proof from local definitions; zero substantive postulates")
    old=SCOPE.read_text(encoding='utf-8')
    if BEGIN in old:
        pre=old.split(BEGIN,1)[0].rstrip();post=old.split(END,1)[1].lstrip('\n')
        new=pre+'\n'+BEGIN+'\n'+'\n'.join(lines)+'\n'+END+'\n'+post
    else:new=old.rstrip()+'\n'+BEGIN+'\n'+'\n'.join(lines)+'\n'+END+'\n'
    SCOPE.write_text(new,encoding='utf-8')
    out={'status':'synced','connections':9,'connection_numbers':numbers,'standalone_signals':['religious-sourcehood'],
      'scope_lines':len(lines),'mapped_para_ids':len(seen),'chapter_axioms':0,
      'foundation_mode':spec['foundation_mode'],'declarations':decls}
    a.report.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(out,ensure_ascii=False))
if __name__=='__main__':main()
