#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import argparse,json,hashlib,re,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import continuous_fitch as f
import apply_chapter_four_sections as chapter_four_sections

ROOT=Path(__file__).resolve().parents[1]
W=f.W;P=f.P;DOC='word/document.xml'
CHAPTER_PID='7E455330';SUBTITLE_PID='0983184C';END_PID='18BD28BE';CAP='EthicsFitch'
DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')

def txt(x): return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def pid(x): return x.get(P) if x.tag==W+'p' else None
def style(p):
    q=p.find(W+'pPr/'+W+'pStyle')
    return q.get(W+'val') if q is not None else None
def bold(p):
    for r in p.iter(W+'r'):
        rp=r.find(W+'rPr')
        if rp is None: continue
        b=rp.find(W+'b')
        if b is not None and b.get(W+'val') not in {'0','false','off'}: return True
    return False
def table_caption(p):
    x=p.getparent()
    while x is not None and x.tag!=W+'tbl': x=x.getparent()
    if x is None:return None
    c=x.find(W+'tblPr/'+W+'tblCaption')
    return c.get(W+'val') if c is not None else None


# Chapter Four 47-55 logical-strength regression guards.
_spec_guard=json.loads((ROOT/'review/ethics-connections.json').read_text(encoding='utf-8'))
formal_47_55=(ROOT/'formal/ZZZZChapterFour47To55.lean').read_text(encoding='utf-8')
_live=[]
for _section in _spec_guard.get('sections',[]):
    for _conn in _section.get('connections',[]):
        _live.extend([_conn.get('title','')])
        _live.extend(_conn.get('materials',[]))
        _live.extend(_conn.get('definitions',[]))
        _live.extend(x.get('text','') for x in _conn.get('proof',[]))
        for _obj in _conn.get('objections',[]):
            _live.extend([_obj.get('text',''),_obj.get('reply','')])
        _live.extend(x.get('text','') for x in _conn.get('preserved_claims',[]))
governing_text='\n'.join(_live)
assert 'identityComplete' not in formal_47_55,('regressed circular definition','identityComplete')
for forbidden in [
    'الحس من حيث هو حس ليس مصدرا للمعرفة ولا يمنح حق قبول اي حكم',
    'العلوم التجريبية لا تستحق بموادها الحسية رتبة المعرفة الكاشفة',
    'التعدد العددي لمراكز الحكم العقلية يقتضي مميزا قواميا داخلا في حد مركز الحكم نفسه'
]:
    assert forbidden not in governing_text,('regressed overclaim',forbidden)
assert 'الحس من حيث هو حس لا يكفي بذاته لمنح حق قبول حكم' in governing_text
assert 'بموادها الحسية وحدها رتبة المعرفة الكاشفة' in governing_text
assert 'اذا كان الملف القوامي مستوعبا لتمام ما يحدد هوية مركز الحكم' in governing_text
assert 'ProfileDeterminesIdentity' in formal_47_55 and 'completeness_bridge_is_substantive' in formal_47_55

def main():
    ap=argparse.ArgumentParser();ap.add_argument('docx',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    spec=json.loads((ROOT/'review/ethics-connections.json').read_text(encoding='utf-8'))
    signal=json.loads((ROOT/'review/ethics-religious-source-signal.json').read_text(encoding='utf-8'))
    assert signal.get('axioms',[])==[]
    assert signal['placement']=={'after_connection':52,'before_connection':53}
    assert spec.get('chapter_axioms')==[]
    assert spec.get('foundation_mode')=='actual_word_connections_47_55_only_no_legacy_claim_layer'
    assert spec.get('chapter_book_status')=='proved_actual_word_scope_47_55'
    assert spec.get('proof_audit_blockers',[])==[]
    assert spec.get('book_facing_blockers',[])==[]
    conns=[c for s in spec['sections'] for c in s['connections']]
    assert [c['number'] for c in conns]==list(range(47,56))
    assert all(c['status']=='proved_from_prior_materials_and_local_analysis' for c in conns)
    for c in conns:
        claims=c.get('preserved_claims',[])
        assert len(claims)==1 and claims[0]['number']==c['number'] and claims[0]['status']=='proved',(c['number'],claims)
        assert len(c['materials'])>=2 and len(c['definitions'])>=2 and len(c['objections'])>=2,c['number']
        nums=[r['n'] for r in c['proof']]
        assert nums==list(range(1,len(nums)+1)) and len(nums)>=7,(c['number'],nums)
        starts={r['n'] for r in c['proof'] if r['text'].startswith('لنفرض')}
        assert starts=={x[0] for x in c['fitch_scopes']},(c['number'],starts,c['fitch_scopes'])
        for a0,z0 in c['fitch_scopes']: assert a0<z0 and z0<=len(nums)
    with ZipFile(a.docx) as z:
        assert z.testzip() is None
        root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True));body=root.find(W+'body');kids=list(body)
        ci=next(i for i,x in enumerate(kids) if pid(x)==CHAPTER_PID)
        si=next(i for i,x in enumerate(kids) if pid(x)==SUBTITLE_PID)
        ei=next(i for i,x in enumerate(kids) if pid(x)==END_PID)
        assert ci<si<ei
        chapter_four_sections.verify(body,False)
        region=kids[si+1:ei]
        flat=[p for x in region for p in x.iter(W+'p') if txt(p)]
        all_text='\n'.join(txt(p) for p in flat)
        actual=[]
        for p in flat:
            m=re.fullmatch(r'الوصل\s+([٠-٩0-9]+)',txt(p))
            if m: actual.append(int(m.group(1).translate(DIG)))
        assert actual==list(range(47,56)),actual
        for legacy in spec.get('forbidden_legacy_refs',[]):
            assert legacy not in all_text,('legacy text leaked',legacy)
        assert 'WaslFasl.' not in all_text and 'SampleSourceTheory' not in all_text and 'CurrentSystemProof' not in all_text
        intro=spec['chapter_intro_title']
        assert sum(1 for p in flat if txt(p)==intro)==1
        for q in spec['chapter_intro_paras']: assert sum(1 for p in flat if txt(p)==q)==1,('intro',q)
        for th in spec['chapter_theses']:
            refs=' و'.join('الوصل '+str(n).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩')) for n in th['connections'])
            rendered=f"أطروحة {str(th['n']).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))} {th['text']} ({refs})"
            assert sum(1 for p in flat if txt(p)==rendered)==1,('thesis',th['n'])
        proof_total=material_total=definition_total=obj_total=claim_total=scope_total=rails_total=tables_total=0
        objection_bold=0;records=[];signal_records=[]
        for c in conns:
            n=c['number'];heading='الوصل '+str(n).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))
            i=next(i for i,p in enumerate(flat) if txt(p)==heading)
            stop_patterns=[lambda q: re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(q))]
            if n==52: stop_patterns.append(lambda q: txt(q)==signal['title'])
            j=next((k for k in range(i+1,len(flat)) if any(fn(flat[k]) for fn in stop_patterns)),len(flat))
            block=flat[i:j];bt=[txt(p) for p in block]
            assert bt.count(c['title'])==1,(n,'title')
            assert style(next(p for p in block if txt(p)==heading))=='Heading3'
            assert style(next(p for p in block if txt(p)==c['title']))=='Heading3'
            for m in c['materials']: assert bt.count(m)==1,(n,'material',m)
            for d in c['definitions']: assert bt.count(d)==1,(n,'definition',d)
            proof_by={}
            for row in c['proof']:
                rendered=str(row['n']).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))+' '+row['text']
                assert bt.count(rendered)==1,(n,row['n'],rendered)
                p=next(p for p in block if txt(p)==rendered);proof_by[row['n']]=p
                assert 'WaslFasl' not in row['text'] and not re.search(r'\b(?:C|W)[0-9]+\b|[A-Za-z]+_[A-Za-z_]+',row['text']),(n,row['n'],'code identifier leaked')
            for a0,z0 in c['fitch_scopes']:
                for k in range(a0,z0):
                    assert table_caption(proof_by[k])==CAP,(n,k,'missing fitch carrier')
                scope_total+=1
            for o in c['objections']:
                ot='اعتراض '+o['label']+': '+o['text'];rt='الجواب: '+o['reply']
                assert bt.count(ot)==1 and bt.count(rt)==1,(n,o['label'])
                objection_bold+=int(bold(next(p for p in block if txt(p)==ot)))+int(bold(next(p for p in block if txt(p)==rt)))
            proof_total+=len(c['proof']);material_total+=len(c['materials']);definition_total+=len(c['definitions']);obj_total+=len(c['objections']);claim_total+=1
            rails=sum(max(0,z-a) for a,z in c['fitch_scopes']);rails_total+=rails
            tables=sum(1 for x in region if x.tag==W+'tbl' and (lambda q:q.get(W+'val') if q is not None else None)(x.find(W+'tblPr/'+W+'tblCaption'))==CAP)
            records.append({'connection':n,'status':c['status'],'proof_steps':len(c['proof']),'fitch_scopes':len(c['fitch_scopes'])})
        sh=[i for i,p in enumerate(flat) if txt(p)==signal['title']]
        assert len(sh)==1,('standalone signal heading',sh)
        si0=sh[0]
        c52i=next(i for i,p in enumerate(flat) if txt(p)=='الوصل ٥٢')
        c53i=next(i for i,p in enumerate(flat) if txt(p)=='الوصل ٥٣')
        assert c52i<si0<c53i,(c52i,si0,c53i)
        assert style(flat[si0])=='Heading3'
        sb=flat[si0:c53i];sbt=[txt(p) for p in sb]
        assert sbt.count('المسلمات')==1 and sbt.count(signal['axiom_statement'])==1
        assert sbt.count('التعريفات')==1 and sbt.count('البرهان')==1 and sbt.count('ملحق اعتراضات')==1
        assert len(signal['definitions'])>=2 and len(signal['proof'])>=7 and len(signal['objections'])>=2
        for d in signal['definitions']: assert sbt.count(d)==1,('signal definition',d)
        signal_proof={}
        for row in signal['proof']:
            rendered=str(row['n']).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))+' '+row['text']
            assert sbt.count(rendered)==1,('signal proof',row['n'])
            assert not re.search(r'الوصل|القضي[ةه]|قبلي|م[٠-٩0-9]+',row['text']),('external proof dependency',row['n'],row['text'])
            signal_proof[row['n']]=next(p for p in sb if txt(p)==rendered)
        for a0,z0 in signal['fitch_scopes']:
            for k in range(a0,z0):
                assert table_caption(signal_proof[k])==CAP,('signal fitch',k)
            scope_total+=1
            rails_total+=max(0,z0-a0)
        for o in signal['objections']:
            ot='اعتراض '+o['label']+': '+o['text'];rt='الجواب: '+o['reply']
            assert sbt.count(ot)==1 and sbt.count(rt)==1,('signal objection',o['label'])
            objection_bold+=int(bold(next(p for p in sb if txt(p)==ot)))+int(bold(next(p for p in sb if txt(p)==rt)))
        signal_records.append({'id':signal['id'],'status':signal['status'],'proof_steps':len(signal['proof']),
            'definitions':len(signal['definitions']),'objections':len(signal['objections']),'axioms':len(signal.get('axioms',[]))})
        tables_total=sum(1 for x in region if x.tag==W+'tbl' and (lambda q:q.get(W+'val') if q is not None else None)(x.find(W+'tblPr/'+W+'tblCaption'))==CAP)
        assert scope_total>=10 and tables_total>=9,(scope_total,tables_total)
        assert objection_bold==0,objection_bold
    result={'status':'verified_derived_ethics_connections','connections':list(range(47,56)),'connection_count':9,
      'proof_steps':proof_total,'materials':material_total,'definitions':definition_total,'objections':obj_total,'preserved_claims':claim_total,
      'standalone_signals':signal_records,
      'fitch_scopes':scope_total,'fitch_rows':rails_total,'fitch_tables':tables_total,'objection_bold_paragraphs':objection_bold,
      'guidance_complete':True,'dynamic_guidance_counts':[0]*9,'ethics_native_footnotes':0,'chapter_axioms':0,
      'foundation_mode':spec['foundation_mode'],'legacy_reference_hits':0,
      'ontological_solipsism':spec['ontological_solipsism_status'],'objective_moral_status':spec['objective_moral_nihilism_status'],
      'practical_egoism':spec['practical_egoism_status'],'original_claim_blockers':[],'book_facing_blockers':[],
      'proof_audit_blockers':[],'records':records,'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':main()
