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
INTERNAL={'المواد السابقة','التعريفات','البرهان','ملحق اعتراضات','ملحوظات وتنبيهات'}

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
        proof_total=material_total=def_total=obj_total=0
        records=[]
        for sec in spec['sections']:
            for conn in sec['connections']:
                n=conn['number'];heading='الوصل '+str(n).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))
                idx=next(i for i,p in enumerate(flat) if txt(p)==heading)
                nxt=next((i for i in range(idx+1,len(flat)) if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(flat[i]))),len(flat))
                block=flat[idx:nxt];bt=[txt(p) for p in block]
                ordered=[]
                if conn.get('prelude_paras'):ordered.append('تمهيد')
                ordered+=['المواد السابقة','التعريفات','البرهان','ملحق اعتراضات']
                if conn.get('clarification_paras'):ordered.append('إشارة - توضيح')
                ordered.append('ملحوظات وتنبيهات')
                pos=[bt.index(x) for x in ordered]
                assert pos==sorted(pos),(n,pos,ordered)
                unit=next(p for p in block if txt(p)==heading);title=next(p for p in block if txt(p)==conn['title'])
                assert style(unit)=='Heading3' and style(title)=='Heading3'
                for h in INTERNAL:
                    p=next(p for p in block if txt(p)==h)
                    assert style(p)=='Normal' and not bold(p),(n,h)
                for m in conn['materials']:assert bt.count(m)==1,(n,'material',m)
                for d in conn['definitions']:assert bt.count(d)==1,(n,'definition',d)
                nums=[x['n'] for x in conn['proof']]
                assert nums==list(range(1,len(nums)+1)),(n,nums)
                assert len(nums)>=6,(n,'proof too short')
                for row in conn['proof']:
                    rendered=str(row['n']).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))+' '+row['text']
                    assert bt.count(rendered)==1,(n,row['n'])
                    if row['n']>1 and not row['text'].startswith(('المطلوب','نعرف','تعرف')):
                        assert '(' in row['text'] and ')' in row['text'],(n,row['n'],'missing local support')
                assert len(conn['materials'])>=2,(n,'materials')
                assert len(conn['definitions'])>=2,(n,'definitions')
                assert len(conn['objections'])>=2,(n,'objections')
                for o in conn['objections']:
                    assert bt.count(f"اعتراض {o['label']}: {o['text']}")==1
                    assert bt.count(f"الجواب: {o['reply']}")==1
                proof_total+=len(conn['proof']);material_total+=len(conn['materials'])
                def_total+=len(conn['definitions']);obj_total+=len(conn['objections'])
                records.append({'connection':n,'status':conn['status'],'proof_steps':len(conn['proof']),
                    'materials':len(conn['materials']),'definitions':len(conn['definitions']),'objections':len(conn['objections'])})
        statuses={r['connection']:r['status'] for r in records}
        assert all(v=='proved_from_prior_materials_and_explicit_definitions' for v in statuses.values()),statuses
    report={'status':'verified_derived_ethics_connections','connections':numbers,'connection_count':len(numbers),
      'proof_steps':proof_total,'materials':material_total,'definitions':def_total,'objections':obj_total,
      'chapter_axioms':0,'foundation_mode':spec['foundation_mode'],'legacy_reference_hits':0,
      'ontological_solipsism':spec['ontological_solipsism_status'],
      'objective_moral_status':spec['objective_moral_nihilism_status'],
      'practical_egoism':spec['practical_egoism_status'],
      'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
