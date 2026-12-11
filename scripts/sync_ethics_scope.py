#!/usr/bin/env python3
from pathlib import Path
import argparse,json
ROOT=Path(__file__).resolve().parents[1]
SCOPE=ROOT/'formal/scope.tsv'
BEGIN='# ethics-rebuild-scope-begin';END='# ethics-rebuild-scope-end'

def group_ids(row):
    headings=[row.get(k) for k in ['unit_pid','title_pid','prelude_heading_pid','claims_heading_pid','material_heading_pid',
      'definition_heading_pid','proof_heading_pid','objection_heading_pid','clarification_heading_pid','notes_heading_pid']]
    headings=[x for x in headings if x]
    return {
      'claim_and_headings':headings+row.get('claim_pids',[]),
      'materials_and_definitions':row['prelude_pids']+row['material_pids']+row['definition_pids'],
      'proof':row['proof_pids'],
      'dialectic_and_guidance':row['objection_reply_pids']+row['clarification_pids']+row['note_pids']}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('ethics_report',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    data=json.loads(a.ethics_report.read_text(encoding='utf-8'));rows=data['scope_rows']
    spec=json.loads((ROOT/'review/ethics-connections.json').read_text(encoding='utf-8'))
    numbers=[r['connection'] for r in rows];assert numbers==list(range(47,55)),numbers
    lines=[];seen=set();declarations={}
    for row in rows:
        n=row['connection'];groups=group_ids(row)
        local=[x for ids in groups.values() for x in ids]
        assert len(local)==len(set(local));assert not (seen & set(local));seen.update(local)
        decls=row['formal_declarations'];assert decls
        declarations[str(n)]=decls
        joined=' and '.join(decls)
        for kind,ids in groups.items():
            assert ids,(n,kind)
            basis={49:'proved exhaustive route taxonomy and original claims 56 and 57 after the C50 ontological result',50:'proved from Claim 52 and the center-constitution versus raw-bearer distinction; the old raw-tag countermodel fails Claim 52',51:'proved empirical boundary and original subject-absence claims after the C50 ontological result',52:'partial: neutrality preservation and bridge extraction are proved while original source exhaustiveness and unrestricted final claim remain open'}.get(n,'derived from exact prior steps and supported local definitions')
            desc=f'باب الأخلاق الوصل {n} — {kind}; {basis}; no chapter postulate'
            lines.append(joined+'\t'+' '.join(ids)+'\t'+desc)
    old=SCOPE.read_text(encoding='utf-8')
    if BEGIN in old:
        pre=old.split(BEGIN,1)[0].rstrip();post=old.split(END,1)[1].lstrip('\n')
        new=pre+'\n'+BEGIN+'\n'+'\n'.join(lines)+'\n'+END+'\n'+post
    else:new=old.rstrip()+'\n'+BEGIN+'\n'+'\n'.join(lines)+'\n'+END+'\n'
    SCOPE.write_text(new,encoding='utf-8')
    result={'status':'synced','connections':len(numbers),'connection_numbers':numbers,'scope_lines':len(lines),
      'mapped_para_ids':len(seen),'chapter_axioms':0,'foundation_mode':spec['foundation_mode'],
      'declarations':declarations}
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':main()
