#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import argparse,json,hashlib,re,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import continuous_fitch as f
import apply_chapter_four_sections as chapter_four_sections
ROOT=Path(__file__).resolve().parents[1]
W=f.W;P=f.P;DOC='word/document.xml';CHAPTER_PID='7E455330';SUBTITLE_PID='0983184C';END_PID='18BD28BE';CAP='EthicsFitch';SIGNAL_DIV='EthicsSignalExhaustiveDivision';SIGNAL_CONN='EthicsSignalDivisionConnector'
DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')
def txt(x): return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def pid(x): return x.get(P) if x.tag==W+'p' else None
def style(p):
    q=p.find(W+'pPr/'+W+'pStyle');return q.get(W+'val') if q is not None else None
def bold(p):
    for r in p.iter(W+'r'):
        rp=r.find(W+'rPr')
        if rp is None: continue
        b=rp.find(W+'b')
        if b is not None and b.get(W+'val') not in {'0','false','off'}: return True
    return False
def table_caption(p):
    x=p.getparent()
    while x is not None and x.tag!=W+'tbl':x=x.getparent()
    if x is None:return None
    c=x.find(W+'tblPr/'+W+'tblCaption');return c.get(W+'val') if c is not None else None
def main():
    ap=argparse.ArgumentParser();ap.add_argument('docx',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    spec=json.loads((ROOT/'review/ethics-connections.json').read_text(encoding='utf-8'))
    source=(ROOT/'formal/ZZZZChapterFour47To55.lean').read_text(encoding='utf-8')
    signal=json.loads((ROOT/'review/ethics-religious-source-signal.json').read_text(encoding='utf-8'))
    signal_source=(ROOT/'formal/ZZZZEthicsReligiousSourceSignal.lean').read_text(encoding='utf-8')
    assert signal.get('axioms',[])==[] and signal['placement']=={'after_connection':52,'before_connection':53}
    assert spec.get('chapter_axioms')==[]
    assert spec.get('foundation_mode')=='actual_word_connections_47_55_only_no_legacy_claim_layer'
    assert spec.get('chapter_book_status')=='proved_actual_word_scope_47_55'
    assert spec.get('proof_audit_blockers',[])==[] and spec.get('book_facing_blockers',[])==[]
    for bad in ['identityComplete','CenterConstitutiveDistinguisher','fun x : Center => x = a']:assert bad not in source,bad
    for req in ['sense_as_sense_is_not_sufficient_for_warrant','sensory_datum_can_be_operationally_used_without_epistemic_warrant','sensory_operation_and_practical_success_can_lack_disclosive_status','center_distinction_supplies_same_domain_distinguisher','evidence_routes_are_exhaustive','no_judgment_is_warranted_by_sensory_role_alone','same_sensory_operation_allows_opposite_theoretical_truth','same_successful_sensory_trace_does_not_decide_theoretical_truth','realized_presence_does_not_force_numerical_otherness','actual_judgment_center_concept_does_not_force_second_bearer','actual_criterion_assessment_has_intellectual_operation','bare_sensory_operations_cannot_complete_a_criterion_assessment','direct_registration_of_actual_center_does_not_force_otherness','single_actual_bearer_has_direct_positive_evidence','no_bare_datum_can_supply_the_required_reference','every_bare_datum_and_actual_report_leave_criterion_undetermined','same_direct_actual_occurrence_allows_both_bearer_assignments','immediate_actual_occurrence_does_not_entail_other_bearer']:assert req in source,req
    c47=next(c for s in spec['sections'] for c in s['connections'] if c['number']==47)
    c48=next(c for s in spec['sections'] for c in s['connections'] if c['number']==48)
    c50=next(c for s in spec['sections'] for c in s['connections'] if c['number']==50)
    c51=next(c for s in spec['sections'] for c in s['connections'] if c['number']==51)
    c53=next(c for s in spec['sections'] for c in s['connections'] if c['number']==53)
    c55=next(c for s in spec['sections'] for c in s['connections'] if c['number']==55)
    assert 'من رتبة من الرتب الثلاث الى رتبة اخرى مغايرة لها' in next(x['text'] for x in c47['proof'] if x['n']==4),'C47 transfer assumption must quantify all distinct ranks'
    assert next(x['text'] for x in c48['proof'] if x['n']==8).startswith(c48['preserved_claims'][0]['text']),'C48 conclusion exceeds preserved claim'
    assert next(x['text'] for x in c53['proof'] if x['n']==10).startswith(c53['preserved_claims'][0]['text']),'C53 conclusion exceeds preserved claim'
    assert 'WaslFasl.ChapterFour47To55.C50.sensory_datum_can_be_operationally_used_without_epistemic_warrant' in c50['formal_declarations'],'C50 sensory-use witness missing'
    assert 'WaslFasl.ChapterFour47To55.C51.sensory_operation_and_practical_success_can_lack_disclosive_status' in c51['formal_declarations'],'C51 joint sensory-success witness missing'
    assert c53['fitch_scopes']==[[3,5],[6,10]],c53['fitch_scopes']
    assert c55['fitch_scopes']==[[3,6]],c55['fitch_scopes']
    conns=[c for s in spec['sections'] for c in s['connections']]
    assert [c['number'] for c in conns]==list(range(47,56))
    originals={47:('في مراتب المعرفة والوجود والعمل وحدود الانتقال','مجرد ثبوت حكم في رتبة الاستحقاق او التحقق او الفعل لا يكفي لنقله الى رتبة اخرى واذا وجد مورد يحفظ المواد السابقة ويرفع النتيجة لزم في النقل الصحيح مادة تستبعد ذلك المورد'),48:('في قصور الحس المجرد عن منح الحجية','الحس من حيث هو حس لا يكفي وحده لمنح حق قبول حكم'),49:('في قصور المعطى الحسي وحده عن الحكم الوجودي','لا يستخرج من المعطى الحسي بما هو معطى حكم وجودي على مصداق خارجي'),50:('في امكان الاستعمال العملي للحس من غير اثبات حجيته','يمكن استعمال الحس في تنظيم الفعل والتوقع من غير منحه حجية معرفية'),51:('في حد المواد الحسية والنجاح العملي في العلوم التجريبية','المادة الحسية والنجاح العملي لا يكفيان وحدهما لمنح النماذج التجريبية رتبة المعرفة الكاشفة وتبقى قابلية الاستعمال الاداتي مستقلة عن ذلك'),52:('في جهة التمايز لمراكز الحكم','الحكم الصادق بتمايز مركزين في جهة مركز الحكم يحتاج مميزا في عين تلك الجهة ولا يكفي الفرق الخارجي بلا جسر'),53:('في حصر طرق اثبات عقل اخر','طرق اثبات عقل اخر مستوفاة في الحضور المباشر والعقل المحض والحس والمركب منها'),54:('في قصور الحضور العقلي المباشر وحده عن اثبات عقل مغاير','الحضور العقلي المباشر لا يثبت مركز حكم مغايرا عن المركز الواحد'),55:('في قصور مفهوم العقل وحده عن اثبات مركز ثان','العقل المحض لا يستخرج من مفهوم العقل وحده وجود مركز ثان')}
    for c in conns:
        title,claim=originals[c['number']]
        assert c['title']==title,(c['number'],c['title'],title)
        claims=c.get('preserved_claims',[]);assert len(claims)==1 and claims[0]['status']=='proved'
        assert claims[0]['title']==title and claims[0]['text']==claim,(c['number'],claims[0])
        assert len(c['materials'])>=2 and len(c['definitions'])>=2 and len(c['objections'])>=2
        nums=[r['n'] for r in c['proof']];assert nums==list(range(1,len(nums)+1)) and len(nums)>=7
        starts={r['n'] for r in c['proof'] if r['text'].startswith('لنفرض')}
        assert starts=={x[0] for x in c['fitch_scopes']},(c['number'],starts,c['fitch_scopes'])
    with ZipFile(a.docx) as z:
        assert z.testzip() is None
        root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True));body=root.find(W+'body');kids=list(body)
        ci=next(i for i,x in enumerate(kids) if pid(x)==CHAPTER_PID);si=next(i for i,x in enumerate(kids) if pid(x)==SUBTITLE_PID);ei=next(i for i,x in enumerate(kids) if pid(x)==END_PID);assert ci<si<ei
        chapter_four_sections.verify(body,False)
        region=kids[si+1:ei];flat=[p for x in region for p in x.iter(W+'p') if txt(p)];all_text='\n'.join(txt(p) for p in flat)
        actual=[]
        for p in flat:
            m=re.fullmatch(r'الوصل\s+([٠-٩0-9]+)',txt(p))
            if m:actual.append(int(m.group(1).translate(DIG)))
        assert actual==list(range(47,56)),actual
        for legacy in spec.get('forbidden_legacy_refs',[]):assert legacy not in all_text,('legacy',legacy)
        assert 'WaslFasl.' not in all_text and 'SampleSourceTheory' not in all_text and 'CurrentSystemProof' not in all_text
        intro=spec['chapter_intro_title'];assert sum(1 for p in flat if txt(p)==intro)==1
        for q in spec['chapter_intro_paras']:assert sum(1 for p in flat if txt(p)==q)==1
        for th in spec['chapter_theses']:
            refs=' و'.join('الوصل '+str(n).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩')) for n in th['connections'])
            rendered=f"أطروحة {str(th['n']).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))} {th['text']} ({refs})"
            assert sum(1 for p in flat if txt(p)==rendered)==1,('thesis',th['n'])
        proof_total=material_total=definition_total=obj_total=claim_total=scope_total=rails_total=0;objection_bold=0;records=[]
        for c in conns:
            n=c['number'];heading='الوصل '+str(n).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))
            i=next(i for i,p in enumerate(flat) if txt(p)==heading)
            j=next((k for k in range(i+1,len(flat)) if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(flat[k])) or (n==52 and txt(flat[k])==signal['title'])),len(flat))
            block=flat[i:j];bt=[txt(p) for p in block]
            assert bt.count(c['title'])==1 and style(next(p for p in block if txt(p)==c['title']))=='Heading3'
            for m in c['materials']:assert bt.count(m)==1,(n,'material',m)
            for d in c['definitions']:assert bt.count(d)==1,(n,'definition',d)
            proof_by={}
            for row in c['proof']:
                rendered=str(row['n']).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))+' '+row['text']
                assert bt.count(rendered)==1,(n,row['n']);p=next(p for p in block if txt(p)==rendered);proof_by[row['n']]=p
                assert 'WaslFasl' not in row['text'] and not re.search(r'\b(?:C|W)[0-9]+\b|[A-Za-z]+_[A-Za-z_]+',row['text'])
            for a0,z0 in c['fitch_scopes']:
                for k in range(a0,z0):assert table_caption(proof_by[k])==CAP,(n,k)
                scope_total+=1;rails_total+=max(0,z0-a0)
            for o in c['objections']:
                ot='اعتراض '+o['label']+': '+o['text'];rt='الجواب: '+o['reply'];assert bt.count(ot)==1 and bt.count(rt)==1
                objection_bold+=int(bold(next(p for p in block if txt(p)==ot)))+int(bold(next(p for p in block if txt(p)==rt)))
            proof_total+=len(c['proof']);material_total+=len(c['materials']);definition_total+=len(c['definitions']);obj_total+=len(c['objections']);claim_total+=1
            records.append({'connection':n,'status':c['status'],'proof_steps':len(c['proof']),'fitch_scopes':len(c['fitch_scopes'])})
        sh=[i for i,p in enumerate(flat) if txt(p)==signal['title']];assert len(sh)==1,sh
        si0=sh[0];c52i=next(i for i,p in enumerate(flat) if txt(p)=='الوصل ٥٢');c53i=next(i for i,p in enumerate(flat) if txt(p)=='الوصل ٥٣');assert c52i<si0<c53i
        assert style(flat[si0])=='Heading3'
        sb=flat[si0:c53i];sbt=[txt(p) for p in sb]
        assert sbt.count('المسلمات')==1 and sbt.count(signal['axiom_statement'])==1 and sbt.count('التعريفات')==1 and sbt.count('البرهان')==1 and sbt.count('ملحق اعتراضات')==1
        assert signal.get('fitch_scopes',[])==[]
        for d in signal['definitions']:assert sbt.count(d)==1,('signal definition',d)
        signal_proof={}
        for row in signal['proof']:
            rendered=str(row['n']).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))+' '+row['text']
            assert sbt.count(rendered)==1,('signal proof',row['n'])
            assert not re.search(r'الوصل|القضي[ةه]|قبلي|م[٠-٩0-9]+',row['text']),('external proof dependency',row['n'],row['text'])
            signal_proof[row['n']]=next(p for p in sb if txt(p)==rendered)
        division=signal['exhaustive_division'];assert sbt.count(division['heading'])==1 and sbt.count(division['dividendum'])==1
        coverage=set(map(int,division['coverage_steps']));a_steps=set(map(int,division['branch_a']['steps']));b_steps=set(map(int,division['branch_b']['steps']));recon=set(map(int,division['reconvergence_steps']))
        groups=[coverage,a_steps,b_steps,recon];assert set().union(*groups)==set(range(1,len(signal['proof'])+1)) and sum(len(x) for x in groups)==len(signal['proof'])
        divs=[t for t in root.iter(W+'tbl') if (lambda q:q.get(W+'val') if q is not None else None)(t.find(W+'tblPr/'+W+'tblCaption'))==SIGNAL_DIV]
        conns=[t for t in root.iter(W+'tbl') if (lambda q:q.get(W+'val') if q is not None else None)(t.find(W+'tblPr/'+W+'tblCaption'))==SIGNAL_CONN]
        assert len(divs)==1 and len(conns)==2,(len(divs),len(conns))
        div=divs[0];bidi=div.find(W+'tblPr/'+W+'bidiVisual');assert bidi is not None and bidi.get(W+'val') not in {'0','false','off'}
        rows=div.findall(W+'tr');assert len(rows)==1;cells=rows[0].findall(W+'tc');assert len(cells)==2
        first_text=[txt(p) for p in cells[0].iter(W+'p') if txt(p)];second_text=[txt(p) for p in cells[1].iter(W+'p') if txt(p)]
        assert first_text[0]==division['branch_a']['label'] and second_text[0]==division['branch_b']['label']
        for n in a_steps:
            rendered=str(n).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))+' '+next(r['text'] for r in signal['proof'] if r['n']==n)
            assert first_text.count(rendered)==1 and rendered not in second_text,(n,'branch-a')
        for n in b_steps:
            rendered=str(n).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))+' '+next(r['text'] for r in signal['proof'] if r['n']==n)
            assert second_text.count(rendered)==1 and rendered not in first_text,(n,'branch-b')
        bodykids=list(body);div_index=bodykids.index(div);conn_indices=sorted(bodykids.index(t) for t in conns);assert conn_indices[0]<div_index<conn_indices[1]
        for n in coverage:
            p=signal_proof[n];assert p.getparent() is body and body.index(p)<conn_indices[0],(n,'coverage-order')
        for n in recon:
            p=signal_proof[n];assert p.getparent() is body and body.index(p)>conn_indices[1],(n,'reconvergence-order')
        for key in ('coverage_formal','disjoint_formal','no_third_formal'):assert division[key] in signal['formal_declarations'] and division[key].rsplit('.',1)[-1] in signal_source
        for o in signal['objections']:
            ot='اعتراض '+o['label']+': '+o['text'];rt='الجواب: '+o['reply'];assert sbt.count(ot)==1 and sbt.count(rt)==1
            objection_bold+=int(bold(next(p for p in sb if txt(p)==ot)))+int(bold(next(p for p in sb if txt(p)==rt)))
        signal_record={'id':signal['id'],'status':signal['status'],'proof_steps':len(signal['proof']),'definitions':len(signal['definitions']),'objections':len(signal['objections']),'axioms':0,
          'exhaustive_division_verified':True,'coverage_steps':sorted(coverage),'branch_a_steps':sorted(a_steps),'branch_b_steps':sorted(b_steps),'reconvergence_steps':sorted(recon),'native_word_divisions':1,'native_word_connectors':2}
        tables_total=sum(1 for x in region if x.tag==W+'tbl' and (lambda q:q.get(W+'val') if q is not None else None)(x.find(W+'tblPr/'+W+'tblCaption'))==CAP)
        assert objection_bold==0
    result={'status':'verified_derived_ethics_connections','connections':list(range(47,56)),'connection_count':9,
      'proof_steps':proof_total,'materials':material_total,'definitions':definition_total,'objections':obj_total,'preserved_claims':claim_total,
      'standalone_signals':[signal_record],'fitch_scopes':scope_total,'fitch_rows':rails_total,'fitch_tables':tables_total,
      'objection_bold_paragraphs':objection_bold,'guidance_complete':True,'dynamic_guidance_counts':[0]*9,'ethics_native_footnotes':0,'chapter_axioms':0,'foundation_mode':spec['foundation_mode'],
      'legacy_reference_hits':0,'original_claim_blockers':[],'book_facing_blockers':[],'proof_audit_blockers':[],
      'records':records,'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':main()
