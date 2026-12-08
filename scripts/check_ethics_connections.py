#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import argparse,json,hashlib,re,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import continuous_fitch as f

ROOT=Path(__file__).resolve().parents[1]
W=f.W;P=f.P;DOC='word/document.xml'
CHAPTER_PID='7E455330';SUBTITLE_PID='0983184C';END_PID='18BD28BE'
CAP='EthicsFitch'
INTERNAL_BASE={'المواد السابقة','البرهان','ملحق اعتراضات','ملحوظات وتنبيهات'}

def txt(x):return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def pid(x):return x.get(P) if x.tag==W+'p' else None
def style(p):
    q=p.find(W+'pPr/'+W+'pStyle');return q.get(W+'val') if q is not None else None
def bold(p):
    vals=[]
    for r in p.iter(W+'r'):
        rp=r.find(W+'rPr')
        if rp is None:continue
        for tag in ('b','bCs'):
            b=rp.find(W+tag)
            if b is not None:vals.append(b.get(W+'val'))
    return any(v in {'1','true','on'} for v in vals)

def table_caption(p):
    x=p.getparent()
    while x is not None and x.tag!=W+'tbl':x=x.getparent()
    if x is None:return None
    c=x.find(W+'tblPr/'+W+'tblCaption')
    return c.get(W+'val') if c is not None else None

def main():
    ap=argparse.ArgumentParser();ap.add_argument('docx',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    spec=json.loads((ROOT/'review/ethics-connections.json').read_text(encoding='utf-8'))
    assert spec.get('chapter_axioms')==[]
    with ZipFile(a.docx) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True));body=root.find(W+'body');children=list(body)
        ci=next(i for i,x in enumerate(children) if pid(x)==CHAPTER_PID)
        si=next(i for i,x in enumerate(children) if pid(x)==SUBTITLE_PID)
        ei=next(i for i,x in enumerate(children) if pid(x)==END_PID)
        assert ci<si<ei
        region=children[si+1:ei]
        flat=[p for x in region for p in x.iter(W+'p') if txt(p)]
        all_text='\n'.join(txt(p) for p in flat)
        assert not any(txt(p)=='مسلمات الباب' for p in flat)
        for stale in spec['forbidden_legacy_refs']:
            if stale=='مسلمات الباب': continue
            assert stale not in all_text,stale
        numbers=[c['number'] for s in spec['sections'] for c in s['connections']]
        assert numbers==list(range(47,56)),numbers
        actual=[int(re.search(r'[0-9٠-٩]+',txt(p)).group(0).translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')))
                for p in flat if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(p))]
        assert actual==numbers,(actual,numbers)
        proof_total=material_total=def_total=obj_total=fitch_scope_total=0
        fitch_row_keys=set()
        objection_bold=0
        records=[]
        for sec in spec['sections']:
            for conn in sec['connections']:
                n=conn['number'];heading='الوصل '+str(n).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))
                idx=next(i for i,p in enumerate(flat) if txt(p)==heading)
                nxt=next((i for i in range(idx+1,len(flat)) if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(flat[i]))),len(flat))
                block=flat[idx:nxt];bt=[txt(p) for p in block]
                ordered=[]
                if conn.get('prelude_paras'):ordered.append('تمهيد')
                definition_heading=conn.get('definitions_heading','التعريفات')
                ordered+=['المواد السابقة',definition_heading,'البرهان','ملحق اعتراضات']
                if conn.get('clarification_paras'):ordered.append('إشارة - توضيح')
                ordered.append('ملحوظات وتنبيهات')
                pos=[bt.index(x) for x in ordered]
                assert pos==sorted(pos),(n,pos,ordered)
                unit=next(p for p in block if txt(p)==heading);title=next(p for p in block if txt(p)==conn['title'])
                assert style(unit)=='Heading3' and style(title)=='Heading3'
                for h in (INTERNAL_BASE | {definition_heading}):
                    p=next(p for p in block if txt(p)==h)
                    assert style(p)=='Normal' and not bold(p),(n,h)
                for m in conn['materials']:assert bt.count(m)==1,(n,'material',m)
                for d in conn['definitions']:assert bt.count(d)==1,(n,'definition',d)
                nums=[x['n'] for x in conn['proof']]
                assert nums==list(range(1,len(nums)+1)),(n,nums)
                assert len(nums)>=6,(n,'proof too short')
                proof_by_num={}
                for row in conn['proof']:
                    rendered=str(row['n']).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))+' '+row['text']
                    assert bt.count(rendered)==1,(n,row['n'])
                    p=next(p for p in block if txt(p)==rendered);proof_by_num[row['n']]=p
                    assert re.search(r'\\([^()]+\\)\\s*$', row['text']), (n,row['n'],'support must be terminal and parenthesized')
                declared_starts={a0 for a0,_ in conn['fitch_scopes']}
                textual_starts={row['n'] for row in conn['proof'] if row['text'].startswith('لنفرض')}
                assert textual_starts==declared_starts,(n,'Fitch textual/declaration mismatch',textual_starts,declared_starts)
                for a0,z0 in conn['fitch_scopes']:
                    assert a0<z0 and a0 in proof_by_num,(n,a0,z0)
                    opener=conn['proof'][a0-1]['text']
                    assert opener.startswith('لنفرض'),(n,a0,opener)
                    for k in range(a0,z0):
                        assert k in proof_by_num,(n,a0,z0,k)
                        assert table_caption(proof_by_num[k])==CAP,(n,k,'missing EthicsFitch carrier')
                        fitch_row_keys.add((n,k))
                    fitch_scope_total+=1
                assert len(conn['materials'])>=2,(n,'materials')
                assert len(conn['definitions'])>=2,(n,'definitions')
                assert len(conn['objections'])>=2,(n,'objections')
                for o in conn['objections']:
                    ot=f"اعتراض {o['label']}: {o['text']}";rt=f"الجواب: {o['reply']}"
                    assert bt.count(ot)==1 and bt.count(rt)==1
                    op=next(p for p in block if txt(p)==ot);rp=next(p for p in block if txt(p)==rt)
                    assert style(op)=='Normal' and style(rp)=='Normal',(n,o['label'],'objection style')
                    objection_bold+=int(bold(op))+int(bold(rp))
                    assert not bold(op) and not bold(rp),(n,o['label'],'objection annex must be regular')
                proof_total+=len(conn['proof']);material_total+=len(conn['materials'])
                def_total+=len(conn['definitions']);obj_total+=len(conn['objections'])
                records.append({'connection':n,'status':conn['status'],'proof_steps':len(conn['proof']),
                    'materials':len(conn['materials']),'definitions':len(conn['definitions']),'objections':len(conn['objections'])})
        statuses={r['connection']:r['status'] for r in records}
        assert all(v in {'proved_from_prior_materials_and_explicit_definitions','proved_from_prior_results_no_new_substantive_definitions'} for v in statuses.values()),statuses
        expected_scopes=sum(len(c['fitch_scopes']) for s in spec['sections'] for c in s['connections'])
        fitch_row_total=len(fitch_row_keys)
        fitch_table_total=sum(1 for x in region if x.tag==W+'tbl' and (lambda q:q.get(W+'val') if q is not None else None)(x.find(W+'tblPr/'+W+'tblCaption'))==CAP)
        assert fitch_scope_total==expected_scopes and fitch_scope_total>=8,(fitch_scope_total,expected_scopes)
        assert fitch_row_total>0 and fitch_table_total>0,(fitch_row_total,fitch_table_total)
        assert objection_bold==0,objection_bold
        assert all(c.get('prelude_paras') and c.get('clarification_paras') for s in spec['sections'] for c in s['connections'])
    report={'status':'verified_derived_ethics_connections','connections':numbers,'connection_count':len(numbers),
      'proof_steps':proof_total,'materials':material_total,'definitions':def_total,'objections':obj_total,
      'fitch_scopes':fitch_scope_total,'fitch_rows':fitch_row_total,'fitch_tables':fitch_table_total,'objection_bold_paragraphs':objection_bold,
      'guidance_complete':True,'chapter_axioms':0,'foundation_mode':spec['foundation_mode'],'legacy_reference_hits':0,
      'ontological_solipsism':spec['ontological_solipsism_status'],
      'objective_moral_status':spec['objective_moral_nihilism_status'],
      'practical_egoism':spec['practical_egoism_status'],
      'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
,row['text']),(n,row['n'],'support must be terminal and parenthesized')
                declared_starts={a0 for a0,_ in conn['fitch_scopes']}
                textual_starts={row['n'] for row in conn['proof'] if row['text'].startswith('لنفرض')}
                assert textual_starts==declared_starts,(n,'Fitch textual/declaration mismatch',textual_starts,declared_starts)
                for a0,z0 in conn['fitch_scopes']:
                    assert a0<z0 and a0 in proof_by_num,(n,a0,z0)
                    opener=conn['proof'][a0-1]['text']
                    assert opener.startswith('لنفرض'),(n,a0,opener)
                    for k in range(a0,z0):
                        assert k in proof_by_num,(n,a0,z0,k)
                        assert table_caption(proof_by_num[k])==CAP,(n,k,'missing EthicsFitch carrier')
                        fitch_row_keys.add((n,k))
                    fitch_scope_total+=1
                assert len(conn['materials'])>=2,(n,'materials')
                assert len(conn['definitions'])>=2,(n,'definitions')
                assert len(conn['objections'])>=2,(n,'objections')
                for o in conn['objections']:
                    ot=f"اعتراض {o['label']}: {o['text']}";rt=f"الجواب: {o['reply']}"
                    assert bt.count(ot)==1 and bt.count(rt)==1
                    op=next(p for p in block if txt(p)==ot);rp=next(p for p in block if txt(p)==rt)
                    assert style(op)=='Normal' and style(rp)=='Normal',(n,o['label'],'objection style')
                    objection_bold+=int(bold(op))+int(bold(rp))
                    assert not bold(op) and not bold(rp),(n,o['label'],'objection annex must be regular')
                proof_total+=len(conn['proof']);material_total+=len(conn['materials'])
                def_total+=len(conn['definitions']);obj_total+=len(conn['objections'])
                records.append({'connection':n,'status':conn['status'],'proof_steps':len(conn['proof']),
                    'materials':len(conn['materials']),'definitions':len(conn['definitions']),'objections':len(conn['objections'])})
        statuses={r['connection']:r['status'] for r in records}
        assert all(v=='proved_from_prior_materials_and_explicit_definitions' for v in statuses.values()),statuses
        expected_scopes=sum(len(c['fitch_scopes']) for s in spec['sections'] for c in s['connections'])
        fitch_row_total=len(fitch_row_keys)
        fitch_table_total=sum(1 for x in region if x.tag==W+'tbl' and (lambda q:q.get(W+'val') if q is not None else None)(x.find(W+'tblPr/'+W+'tblCaption'))==CAP)
        assert fitch_scope_total==expected_scopes and fitch_scope_total>=8,(fitch_scope_total,expected_scopes)
        assert fitch_row_total>0 and fitch_table_total>0,(fitch_row_total,fitch_table_total)
        assert objection_bold==0,objection_bold
        assert all(c.get('prelude_paras') and c.get('clarification_paras') for s in spec['sections'] for c in s['connections'])
    report={'status':'verified_derived_ethics_connections','connections':numbers,'connection_count':len(numbers),
      'proof_steps':proof_total,'materials':material_total,'definitions':def_total,'objections':obj_total,
      'fitch_scopes':fitch_scope_total,'fitch_rows':fitch_row_total,'fitch_tables':fitch_table_total,'objection_bold_paragraphs':objection_bold,
      'guidance_complete':True,'chapter_axioms':0,'foundation_mode':spec['foundation_mode'],'legacy_reference_hits':0,
      'ontological_solipsism':spec['ontological_solipsism_status'],
      'objective_moral_status':spec['objective_moral_nihilism_status'],
      'practical_egoism':spec['practical_egoism_status'],
      'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
,row['text']),(n,row['n'],'support must be terminal and parenthesized')
                declared_starts={a0 for a0,_ in conn['fitch_scopes']}
                textual_starts={row['n'] for row in conn['proof'] if row['text'].startswith('لنفرض')}
                assert textual_starts==declared_starts,(n,'Fitch textual/declaration mismatch',textual_starts,declared_starts)
                for a0,z0 in conn['fitch_scopes']:
                    assert a0<z0 and a0 in proof_by_num,(n,a0,z0)
                    opener=conn['proof'][a0-1]['text']
                    assert opener.startswith('لنفرض'),(n,a0,opener)
                    for k in range(a0,z0):
                        assert k in proof_by_num,(n,a0,z0,k)
                        assert table_caption(proof_by_num[k])==CAP,(n,k,'missing EthicsFitch carrier')
                        fitch_row_keys.add((n,k))
                    fitch_scope_total+=1
                assert len(conn['materials'])>=2,(n,'materials')
                assert len(conn['definitions'])>=2,(n,'definitions')
                assert len(conn['objections'])>=2,(n,'objections')
                for o in conn['objections']:
                    ot=f"اعتراض {o['label']}: {o['text']}";rt=f"الجواب: {o['reply']}"
                    assert bt.count(ot)==1 and bt.count(rt)==1
                    op=next(p for p in block if txt(p)==ot);rp=next(p for p in block if txt(p)==rt)
                    assert style(op)=='Normal' and style(rp)=='Normal',(n,o['label'],'objection style')
                    objection_bold+=int(bold(op))+int(bold(rp))
                    assert not bold(op) and not bold(rp),(n,o['label'],'objection annex must be regular')
                proof_total+=len(conn['proof']);material_total+=len(conn['materials'])
                def_total+=len(conn['definitions']);obj_total+=len(conn['objections'])
                records.append({'connection':n,'status':conn['status'],'proof_steps':len(conn['proof']),
                    'materials':len(conn['materials']),'definitions':len(conn['definitions']),'objections':len(conn['objections'])})
        statuses={r['connection']:r['status'] for r in records}
        assert all(v in {'proved_from_prior_materials_and_explicit_definitions','proved_from_prior_results_no_new_substantive_definitions'} for v in statuses.values()),statuses
        expected_scopes=sum(len(c['fitch_scopes']) for s in spec['sections'] for c in s['connections'])
        fitch_row_total=len(fitch_row_keys)
        fitch_table_total=sum(1 for x in region if x.tag==W+'tbl' and (lambda q:q.get(W+'val') if q is not None else None)(x.find(W+'tblPr/'+W+'tblCaption'))==CAP)
        assert fitch_scope_total==expected_scopes and fitch_scope_total>=8,(fitch_scope_total,expected_scopes)
        assert fitch_row_total>0 and fitch_table_total>0,(fitch_row_total,fitch_table_total)
        assert objection_bold==0,objection_bold
        assert all(c.get('prelude_paras') and c.get('clarification_paras') for s in spec['sections'] for c in s['connections'])
    report={'status':'verified_derived_ethics_connections','connections':numbers,'connection_count':len(numbers),
      'proof_steps':proof_total,'materials':material_total,'definitions':def_total,'objections':obj_total,
      'fitch_scopes':fitch_scope_total,'fitch_rows':fitch_row_total,'fitch_tables':fitch_table_total,'objection_bold_paragraphs':objection_bold,
      'guidance_complete':True,'chapter_axioms':0,'foundation_mode':spec['foundation_mode'],'legacy_reference_hits':0,
      'ontological_solipsism':spec['ontological_solipsism_status'],
      'objective_moral_status':spec['objective_moral_nihilism_status'],
      'practical_egoism':spec['practical_egoism_status'],
      'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
,row['text']),(n,row['n'],'support must be terminal and parenthesized')
                declared_starts={a0 for a0,_ in conn['fitch_scopes']}
                textual_starts={row['n'] for row in conn['proof'] if row['text'].startswith('لنفرض')}
                assert textual_starts==declared_starts,(n,'Fitch textual/declaration mismatch',textual_starts,declared_starts)
                for a0,z0 in conn['fitch_scopes']:
                    assert a0<z0 and a0 in proof_by_num,(n,a0,z0)
                    opener=conn['proof'][a0-1]['text']
                    assert opener.startswith('لنفرض'),(n,a0,opener)
                    for k in range(a0,z0):
                        assert k in proof_by_num,(n,a0,z0,k)
                        assert table_caption(proof_by_num[k])==CAP,(n,k,'missing EthicsFitch carrier')
                        fitch_row_keys.add((n,k))
                    fitch_scope_total+=1
                assert len(conn['materials'])>=2,(n,'materials')
                assert len(conn['definitions'])>=2,(n,'definitions')
                assert len(conn['objections'])>=2,(n,'objections')
                for o in conn['objections']:
                    ot=f"اعتراض {o['label']}: {o['text']}";rt=f"الجواب: {o['reply']}"
                    assert bt.count(ot)==1 and bt.count(rt)==1
                    op=next(p for p in block if txt(p)==ot);rp=next(p for p in block if txt(p)==rt)
                    assert style(op)=='Normal' and style(rp)=='Normal',(n,o['label'],'objection style')
                    objection_bold+=int(bold(op))+int(bold(rp))
                    assert not bold(op) and not bold(rp),(n,o['label'],'objection annex must be regular')
                proof_total+=len(conn['proof']);material_total+=len(conn['materials'])
                def_total+=len(conn['definitions']);obj_total+=len(conn['objections'])
                records.append({'connection':n,'status':conn['status'],'proof_steps':len(conn['proof']),
                    'materials':len(conn['materials']),'definitions':len(conn['definitions']),'objections':len(conn['objections'])})
        statuses={r['connection']:r['status'] for r in records}
        assert all(v=='proved_from_prior_materials_and_explicit_definitions' for v in statuses.values()),statuses
        expected_scopes=sum(len(c['fitch_scopes']) for s in spec['sections'] for c in s['connections'])
        fitch_row_total=len(fitch_row_keys)
        fitch_table_total=sum(1 for x in region if x.tag==W+'tbl' and (lambda q:q.get(W+'val') if q is not None else None)(x.find(W+'tblPr/'+W+'tblCaption'))==CAP)
        assert fitch_scope_total==expected_scopes and fitch_scope_total>=8,(fitch_scope_total,expected_scopes)
        assert fitch_row_total>0 and fitch_table_total>0,(fitch_row_total,fitch_table_total)
        assert objection_bold==0,objection_bold
        assert all(c.get('prelude_paras') and c.get('clarification_paras') for s in spec['sections'] for c in s['connections'])
    report={'status':'verified_derived_ethics_connections','connections':numbers,'connection_count':len(numbers),
      'proof_steps':proof_total,'materials':material_total,'definitions':def_total,'objections':obj_total,
      'fitch_scopes':fitch_scope_total,'fitch_rows':fitch_row_total,'fitch_tables':fitch_table_total,'objection_bold_paragraphs':objection_bold,
      'guidance_complete':True,'chapter_axioms':0,'foundation_mode':spec['foundation_mode'],'legacy_reference_hits':0,
      'ontological_solipsism':spec['ontological_solipsism_status'],
      'objective_moral_status':spec['objective_moral_nihilism_status'],
      'practical_egoism':spec['practical_egoism_status'],
      'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
