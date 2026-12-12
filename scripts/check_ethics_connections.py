#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import apply_chapter_four_sections as chapter_four_sections
import argparse,json,hashlib,re,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import continuous_fitch as f

ROOT=Path(__file__).resolve().parents[1]
W=f.W;P=f.P;DOC='word/document.xml';FN='word/footnotes.xml'
CHAPTER_PID='7E455330';SUBTITLE_PID='0983184C';END_PID='18BD28BE'
CAP='EthicsFitch'
INTERNAL_BASE={'المطالب الاصلية المحفوظة','المواد السابقة','المواد المعتمدة','المسلمات','البرهان','ملحق اعتراضات'}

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

def paragraph_bidi(p):
    n=p.find(W+'pPr/'+W+'bidi')
    return n is not None and n.get(W+'val') not in {'0','false','off'}

def citation_runs_rtl(p):
    seen=False
    for r in p.iter(W+'r'):
        t=''.join(x.text or '' for x in r.iter(W+'t'))
        if not any(ch in t for ch in '()٠١٢٣٤٥٦٧٨٩مت'):
            continue
        seen=True
        rp=r.find(W+'rPr')
        if rp is None:return False
        n=rp.find(W+'rtl')
        if n is None or n.get(W+'val') in {'0','false','off'}:return False
    return seen

def balanced_parentheses(s):
    depth=0
    for ch in s:
        if ch=='(': depth+=1
        elif ch==')':
            depth-=1
            if depth<0:return False
    return depth==0

def local_numeric_support_refs(s):
    tail=s[s.rfind('(')+1:s.rfind(')')] if '(' in s and ')' in s else ''
    tail=re.sub(r'[مت][٠-٩]+(?:–[مت]?[٠-٩]+)?','',tail)
    tr=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')
    out=[]
    for m in re.finditer(r'(?<![٠-٩])([٠-٩]+)(?:–([٠-٩]+))?',tail):
        a=int(m.group(1).translate(tr));b=int((m.group(2) or m.group(1)).translate(tr))
        out.extend(range(min(a,b),max(a,b)+1))
    return out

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
    expected_mode='derived_connections_from_exact_prior_steps_no_chapter_postulates_with_open_claims_49_50_51_52'
    assert spec.get('foundation_mode')==expected_mode,spec.get('foundation_mode')
    assert spec.get('ontological_solipsism_status')=='blocked_by_uneliminated_individual_constitutive_differentiator',spec.get('ontological_solipsism_status')
    assert spec.get('objective_moral_nihilism_status')=='proved_only_for_explicit_neutral_system_original_claim_72_partial',spec.get('objective_moral_nihilism_status')
    blocker_connections={int(x['connection']) for x in spec.get('proof_audit_blockers',[])}
    assert blocker_connections=={49,50,51,52},blocker_connections
    assert spec.get('chapter_book_status')=='open_on_original_claims_49_50_51_52',spec.get('chapter_book_status')
    book_blockers={int(x['connection']) for x in spec.get('book_facing_blockers',[])}
    assert book_blockers=={49,50,51,52},book_blockers
    assert 'review_only_original_claim_gaps' not in spec,'original claims cannot be demoted to review-only gaps'
    ledger_terms=('المطلب ','المطلبان ','المطالب ','بلفظه المحفوظ','بلفظها المحفوظ','تغلق المطالب','اغلاق المطلب','إغلاق المطلب')
    all_connections=[c for sec in spec['sections'] for c in sec['connections']]
    for c in all_connections:
        for row in c.get('proof',[]):
            assert not any(term in row.get('text','') for term in ledger_terms),(c['number'],row.get('n'),'review-ledger language in proof row')
        for obj in c.get('objections',[]):
            assert not any(term in obj.get('reply','') for term in ledger_terms),(c['number'],obj.get('label'),'review-ledger language in objection reply')
    with ZipFile(a.docx) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True));body=root.find(W+'body');children=list(body)
        assert FN in z.namelist(),FN
        fnroot=E.fromstring(z.read(FN),E.XMLParser(huge_tree=True))
        footnotes={int(n.get(W+'id')):n for n in fnroot.findall(W+'footnote') if int(n.get(W+'id'))>0}
        ci=next(i for i,x in enumerate(children) if pid(x)==CHAPTER_PID)
        si=next(i for i,x in enumerate(children) if pid(x)==SUBTITLE_PID)
        ei=next(i for i,x in enumerate(children) if pid(x)==END_PID)
        assert ci<si<ei
        chapter_four_sections.verify(body,False)
        region=children[si+1:ei]
        flat=[p for x in region for p in x.iter(W+'p') if txt(p)]
        all_text='\n'.join(txt(p) for p in flat)
        intro_title=spec.get('chapter_intro_title')
        intro_paras=spec.get('chapter_intro_paras',[])
        assert intro_title=='تمهيد باب الاخلاق',('unexpected ethics chapter prelude title',intro_title)
        assert len(intro_paras)>=6,('merged ethics prelude too short',len(intro_paras))
        intro_heading=next(p for p in flat if txt(p)==intro_title)
        assert style(intro_heading)=='Heading2',(intro_title,style(intro_heading))
        assert all(txt(p)!='المقدمة لباب الاخلاق' for p in flat),('old ethics heading must be merged into the new prelude title')
        for q in intro_paras:
            assert sum(1 for p in flat if txt(p)==q)==1,('intro paragraph',q)
        theses=spec.get('chapter_theses',[])
        thesis_headings=[p for p in flat if txt(p)=='الأطروحات الجديدة']
        if theses:
            assert len(thesis_headings)==1,('chapter thesis heading',len(thesis_headings))
            thesis_heading=thesis_headings[0]
            assert flat.index(intro_heading)<flat.index(thesis_heading),('ethics prelude must precede chapter theses')
            assert style(thesis_heading)=='Heading3'
        else:
            assert not thesis_headings,('review thesis layer leaked into book')
        tr=str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩')
        for th in theses:
            refs=' و'.join('الوصل '+str(n).translate(tr) for n in th.get('connections',[]))
            suffix=' ('+refs+')' if refs else ''
            rendered='أطروحة '+str(th['n']).translate(tr)+' '+th['text']+suffix
            assert sum(1 for p in flat if txt(p)==rendered)==1,('chapter thesis',th['n'])
        def verify_guidance(items,block,label):
            out=[]
            bt=[txt(p) for p in block]
            for g in items:
                paras=g.get('paras',[])
                assert paras,(label,g['id'],'empty guidance')
                first=next(i for i,p in enumerate(block) if txt(p)==paras[0])
                heads=[p for p in block[:first] if style(p)=='Heading3']
                assert heads and txt(heads[-1])==g['title'],(label,g['id'],'guidance heading',txt(heads[-1]) if heads else None)
                hp=heads[-1]
                assert style(hp)=='Heading3',(label,g['id'],'guidance heading style')
                for i,q in enumerate(paras,1):
                    assert bt.count(q)==1,(label,g['id'],i,'guidance paragraph')
                    p=next(p for p in block if txt(p)==q)
                    assert style(p)=='Normal' and not bold(p),(label,g['id'],i,'guidance paragraph style')
                    refs=[int(x.get(W+'id')) for x in p.iter(W+'footnoteReference')]
                    expected=[x for x in g.get('footnotes',[]) if int(x.get('paragraph',0))==i]
                    assert len(refs)==len(expected),(label,g['id'],i,'footnote ref count',refs,expected)
                    for rid,exp in zip(refs,expected):
                        assert rid in footnotes,(label,g['id'],i,'missing footnote',rid)
                        note=footnotes[rid]
                        assert txt(note)==exp['text'],(label,g['id'],i,'footnote text',rid)
                        np=next(note.iter(W+'p'))
                        assert paragraph_bidi(np),(label,g['id'],i,'footnote bidi',rid)
                        st=np.find(W+'pPr/'+W+'pStyle')
                        assert st is not None and st.get(W+'val')=='FootnoteText',(label,g['id'],i,'footnote style',rid)
                    out.extend(refs)
            return out
        chapter_footnotes=verify_guidance(spec.get('chapter_guidance',[]),flat,'chapter')
        assert not any(txt(p)=='مسلمات الباب' for p in flat)
        assert not any(txt(p)=='المسلمات' for p in flat),('ethics materials must not be presented as chapter postulates')
        forbidden_book_meta=('المطالب الاصلية المحفوظة','المطالب الأصلية المحفوظة','المواد المعتمدة','نثبت في هذا الوصل الدعوى الآتية','مبرهن جزئيا','مبرهن جزئيًا','محلول جزئيا','محلول فرعيا')
        for marker in forbidden_book_meta:
            assert marker not in all_text,('review metadata leaked into ethics book text',marker)
        assert 'المؤلف' not in all_text,('author metanarration leaked into ethics book text')
        for stale in spec['forbidden_legacy_refs']:
            if stale=='مسلمات الباب': continue
            assert stale not in all_text,stale
        numbers=[c['number'] for s in spec['sections'] for c in s['connections']]
        assert numbers==list(range(47,55)),numbers
        actual=[int(re.search(r'[0-9٠-٩]+',txt(p)).group(0).translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')))
                for p in flat if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(p))]
        assert actual==numbers,(actual,numbers)
        proof_total=material_total=def_total=obj_total=claim_total=fitch_scope_total=0
        fitch_row_keys=set()
        objection_bold=0;guidance_footnotes=set(chapter_footnotes)
        records=[]
        for sec in spec['sections']:
            for conn in sec['connections']:
                n=conn['number'];heading='الوصل '+str(n).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))
                idx=next(i for i,p in enumerate(flat) if txt(p)==heading)
                nxt=next((i for i in range(idx+1,len(flat)) if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(flat[i]))),len(flat))
                block=flat[idx:nxt];bt=[txt(p) for p in block]
                guidance=conn.get('guidance_items',[])
                before=[g for g in guidance if g.get('placement')=='before_materials']
                after_proof=[g for g in guidance if g.get('placement')=='after_proof']
                after_objections=[g for g in guidance if g.get('placement')=='after_objections']
                assert len(before)+len(after_proof)+len(after_objections)==len(guidance),(n,'unsupported guidance placement')
                materials_heading=conn.get('materials_heading','المقدمات')
                definition_heading=conn.get('definitions_heading','التعريفات')
                ordered=[g['title'] for g in before]+[materials_heading,definition_heading,'البرهان']+[g['title'] for g in after_proof]+['ملحق اعتراضات']+[g['title'] for g in after_objections]
                pos=[bt.index(x) for x in ordered]
                assert pos==sorted(pos),(n,pos,ordered)
                guidance_refs=verify_guidance(guidance,block,n)
                unit=next(p for p in block if txt(p)==heading);title=next(p for p in block if txt(p)==conn['title'])
                assert style(unit)=='Heading3' and style(title)=='Heading3'
                for h in ({materials_heading,definition_heading,'البرهان','ملحق اعتراضات'}):
                    p=next(p for p in block if txt(p)==h)
                    assert style(p)=='Normal' and not bold(p),(n,h)
                claims=conn.get('preserved_claims',[])
                assert claims,(n,'missing preserved original claims')
                forbidden_review_labels=('[مبرهن]','[خلاصة مبرهنة]','[مبرهن جزئيا]','[مفتوح]','[غير مصنف]')
                assert all(label not in text for label in forbidden_review_labels for text in bt),(n,'review-status label leaked into book text')
                for q in claims:
                    assert q.get('status') in {'proved','proved_summary','partial','open'},(n,q.get('number'),'invalid claim status',q.get('status'))
                    rendered=f"مطلب {str(q['number']).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))} {q['text']}"
                    assert rendered not in bt,(n,'review-ledger claim leaked into book',q['number'])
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
                    if n in {47,48,49,50,51,52,53,54}:
                        assert not re.search(r'(?:الوصل|القضية|قبلي|صدر الباب) *[٠-٩0-9]|C[0-9]|W[0-9]',row['text']),(n,row['n'],'external citation inside proof')
                        assert row['text'].rstrip().endswith(')') and '(' in row['text'], (n,row['n'],'support must be terminal and parenthesized')
                        assert balanced_parentheses(row['text']),(n,row['n'],'unbalanced logical parentheses')
                        refs=local_numeric_support_refs(row['text'])
                        assert all(k < row['n'] for k in refs),(n,row['n'],'forward or self proof citation',refs,row['text'])
                        assert paragraph_bidi(p),(n,row['n'],'proof paragraph is not bidi')
                        assert citation_runs_rtl(p),(n,row['n'],'proof citation run is not rtl')
                    elif row['n']>1 and not row['text'].startswith(('المطلوب','نعرف','تعرف')):
                        assert '(' in row['text'] and ')' in row['text'],(n,row['n'],'missing local support')
                if n in {47,48,49,50,51,52,53,54}:
                    assert materials_heading=='المقدمات',(n,'materials heading')
                    assert definition_heading=='التعريفات',(n,'definitions heading')
                    assert all(re.match(r'^م[٠-٩]+ ',x) for x in conn['materials']),(n,'unnumbered material')
                    assert all(re.match(r'^ت[٠-٩]+\*? ',x) for x in conn['definitions']),(n,'unnumbered definition')
                    support_token=re.compile(r'(?:القضية|قضية|ق[٠-٩0-9]+|الوصل|وصل|قبلي|المبرهنة|الخطوة|الخطوات|النتيجة|م[٠-٩0-9]+|ت[٠-٩0-9]+)')
                    assert all(support_token.search(x) for x in conn['materials']),(n,'material lacks prior support citation')
                    starred=[x for x in conn['definitions'] if re.match(r'^ت[٠-٩]+\* ',x)]
                    assert all(support_token.search(x) for x in starred),(n,'starred definition lacks prior support',[x for x in starred if not support_token.search(x)])
                    boilerplate=('اثبات الاعتماد ان هذه المادة تستعمل بالقدر المثبت','اثبات سلامة الحد')
                    assert not any(b in x for b in boilerplate for x in conn['materials']+conn['definitions']),(n,'repetitive proof certificate returned')
                    assert all(x.rstrip().endswith(')') and balanced_parentheses(x) for x in conn['materials']),(n,'material source parentheses')
                    for definition in conn['definitions']:
                        assert definition.rstrip().endswith(')') and balanced_parentheses(definition),(n,'definition must carry prior support',definition)
                        assert re.match(r'^ت[٠-٩]+\*? ',definition),(n,'malformed definition label',definition)
                        support=definition[definition.rfind('(')+1:definition.rfind(')')]
                        assert re.search(r'(?:م[٠-٩]+|ت[٠-٩]+|الوصل\s+[٠-٩0-9]+|القضية|قبلي)',support),(n,'definition has no explicit support handle',definition)
                    for material in conn['materials']:
                        refs=re.findall(r'الوصل\s+[٠-٩0-9]+',material)
                        if refs:
                            assert re.search(r'(?:الخطوة|الخطوات|المبرهنة|النتيجة|ت[٠-٩0-9]+|م[٠-٩0-9]+)',material),(n,'broad connection citation without exact locator',material)
                    for material in conn['materials']:
                        mp=next(p for p in block if txt(p)==material)
                        assert paragraph_bidi(mp),(n,'material not bidi',material)
                        assert citation_runs_rtl(mp),(n,'assumption citation run not rtl',material)
                    for definition in conn['definitions']:
                        dp=next(p for p in block if txt(p)==definition)
                        assert paragraph_bidi(dp),(n,'definition not bidi',definition)
                    for obj in conn['objections']:
                        assert not re.search(r'(?:الوصل|القضية|قبلي|صدر الباب) *[٠-٩0-9]|C[0-9]|W[0-9]',obj['reply']),(n,obj['label'],'external citation in reply')
                        assert obj['reply'].rstrip().endswith(')') and '(' in obj['reply'],(n,obj['label'],'reply support must be local and terminal')
                        assert balanced_parentheses(obj['reply']),(n,obj['label'],'unbalanced reply parentheses')
                        rp=next(p for p in block if txt(p)=='الجواب: '+obj['reply'])
                        assert paragraph_bidi(rp),(n,obj['label'],'reply paragraph is not bidi')
                        assert citation_runs_rtl(rp),(n,obj['label'],'reply citation run is not rtl')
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
                def_total+=len(conn['definitions']);obj_total+=len(conn['objections']);claim_total+=len(conn.get('preserved_claims',[]))
                guidance_footnotes.update(guidance_refs)
                records.append({'connection':n,'status':conn['status'],'proof_steps':len(conn['proof']),
                    'materials':len(conn['materials']),'definitions':len(conn['definitions']),'objections':len(conn['objections']),
                    'claims':len(conn.get('preserved_claims',[])),'guidance_items':len(guidance)})
        obligation_records=[]
        obligations=spec.get('dialectical_obligations',[])
        assert [o['number'] for o in obligations]==[14],([o['number'] for o in obligations])
        for ob in obligations:
            n=ob['number']
            heading='الإلزام '+str(n).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))
            idx=next(i for i,p in enumerate(flat) if txt(p)==heading)
            next_connection=next(i for i in range(idx+1,len(flat)) if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(flat[i])))
            block=flat[idx:next_connection];bt=[txt(p) for p in block]
            assert ob['after_connection']==52,(n,'unexpected placement metadata')
            c52_idx=next(i for i,p in enumerate(flat) if txt(p)=='الوصل ٥٢')
            c53_idx=next(i for i,p in enumerate(flat) if txt(p)=='الوصل ٥٣')
            assert c52_idx<idx<c53_idx,(n,c52_idx,idx,c53_idx)
            unit=next(p for p in block if txt(p)==heading)
            title=next(p for p in block if txt(p)==ob['title'])
            assert style(unit)=='Heading3' and style(title)=='Heading3',(n,'heading style')
            for h in ('المقدمات','التعريفات','البرهان','ملحق اعتراضات'):
                p=next(p for p in block if txt(p)==h)
                assert style(p)=='Normal' and not bold(p),(n,h)
            assert len(ob['materials'])>=2 and len(ob['definitions'])>=2 and len(ob['objections'])>=2,(n,'thin obligation')
            assert all(re.match(r'^م[٠-٩]+ ',x) for x in ob['materials']),(n,'unnumbered material')
            assert all(re.match(r'^ت[٠-٩]+\*? ',x) for x in ob['definitions']),(n,'unnumbered definition')
            for material in ob['materials']:
                assert bt.count(material)==1,(n,'material',material)
                assert material.rstrip().endswith(')') and balanced_parentheses(material),(n,'material support',material)
                mp=next(p for p in block if txt(p)==material)
                assert paragraph_bidi(mp) and citation_runs_rtl(mp),(n,'material bidi',material)
            for definition in ob['definitions']:
                assert bt.count(definition)==1,(n,'definition',definition)
                assert definition.rstrip().endswith(')') and balanced_parentheses(definition),(n,'definition support',definition)
                dp=next(p for p in block if txt(p)==definition)
                assert paragraph_bidi(dp),(n,'definition bidi',definition)
            nums=[x['n'] for x in ob['proof']]
            assert nums==list(range(1,len(nums)+1)),(n,nums)
            proof_by_num={}
            for row in ob['proof']:
                rendered=str(row['n']).translate(str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩'))+' '+row['text']
                assert bt.count(rendered)==1,(n,row['n'])
                p=next(p for p in block if txt(p)==rendered);proof_by_num[row['n']]=p
                assert row['text'].rstrip().endswith(')') and '(' in row['text'],(n,row['n'],'support')
                assert balanced_parentheses(row['text']),(n,row['n'],'balanced support')
                refs=local_numeric_support_refs(row['text'])
                assert all(k<row['n'] for k in refs),(n,row['n'],'forward citation',refs)
                assert paragraph_bidi(p) and citation_runs_rtl(p),(n,row['n'],'proof bidi')
            declared_starts={a0 for a0,_ in ob.get('fitch_scopes',[])}
            textual_starts={row['n'] for row in ob['proof'] if row['text'].startswith('لنفرض')}
            assert textual_starts==declared_starts,(n,'Fitch textual/declaration mismatch',textual_starts,declared_starts)
            for a0,z0 in ob.get('fitch_scopes',[]):
                assert a0<z0 and a0 in proof_by_num,(n,a0,z0)
                for k in range(a0,z0):
                    assert k in proof_by_num,(n,a0,z0,k)
                    assert table_caption(proof_by_num[k])==CAP,(n,k,'missing EthicsFitch carrier')
                    fitch_row_keys.add((f'obligation:{n}',k))
                fitch_scope_total+=1
            for o in ob['objections']:
                ot=f"اعتراض {o['label']}: {o['text']}";rt=f"الجواب: {o['reply']}"
                assert bt.count(ot)==1 and bt.count(rt)==1,(n,o['label'])
                op=next(p for p in block if txt(p)==ot);rp=next(p for p in block if txt(p)==rt)
                assert style(op)=='Normal' and style(rp)=='Normal' and not bold(op) and not bold(rp),(n,o['label'],'objection style')
                assert o['reply'].rstrip().endswith(')') and balanced_parentheses(o['reply']),(n,o['label'],'reply support')
                assert paragraph_bidi(rp) and citation_runs_rtl(rp),(n,o['label'],'reply bidi')
            assert ob['formal_declarations'],(n,'missing formal declarations')
            proof_total+=len(ob['proof']);material_total+=len(ob['materials'])
            def_total+=len(ob['definitions']);obj_total+=len(ob['objections'])
            obligation_records.append({'obligation':n,'status':ob['status'],'proof_steps':len(ob['proof']),
                'materials':len(ob['materials']),'definitions':len(ob['definitions']),'objections':len(ob['objections'])})
        claim_status={(c['number'],q['number']):q['status'] for c in all_connections for q in c.get('preserved_claims',[])}
        assert claim_status[(49,54)]=='proved' and claim_status[(49,55)]=='proved',claim_status
        assert claim_status[(49,56)]=='partial' and claim_status[(49,57)]=='open',claim_status
        assert claim_status[(50,58)]=='open' and claim_status[(50,59)]=='open',claim_status
        assert claim_status[(51,64)]=='open' and claim_status[(51,65)]=='partial',claim_status
        assert claim_status[(52,67)]=='partial' and claim_status[(52,72)]=='partial',claim_status
        forbidden_proof_stamps=('فثبت','فيثبت','فلزم','فيلزم','فينتج','فيترتب','نختبر','نثبت الان','نثبت الآن','ويثبت بذلك','وبذلك','وعليه','وبالمثل','النتيجة الاقوى','النتيجة الأقوى')
        proof_text=' '.join(row['text'] for c in all_connections for row in c.get('proof',[]))
        assert not any(x in proof_text for x in forbidden_proof_stamps),('formulaic proof stamp returned',[x for x in forbidden_proof_stamps if x in proof_text])
        forbidden_work_state=('يحتاج برهان','يحتاج اثبات','يحتاج إثبات','يحتاج انتقالا مستقلا','يحتاج انتقالًا مستقلا','محتاجين مادة','يبقى مفتوح','بقي مفتوح','غير محسوم','غير مغلق','لم يثبت بعد','سيثبت','سيبرهن','سنبرهن','لم يستوف')
        assert not any(x in proof_text for x in forbidden_work_state),('review work-state language leaked into proof',[x for x in forbidden_work_state if x in proof_text])
        q57=next(q for c in all_connections if c['number']==49 for q in c['preserved_claims'] if q['number']==57)
        assert '٥٤' not in q57.get('note',''),q57.get('note')
        c52=next(c for c in all_connections if c['number']==52)
        c52_decls=set(c52.get('formal_declarations',[]))
        assert 'WaslFasl.EthicsDerivedConnections.C52.six_named_families_do_not_exhaust_arbitrary_source_space' in c52_decls,(52,'missing source-exhaustiveness independence declaration')
        assert 'WaslFasl.EthicsDerivedConnections.C52.neutral_system_does_not_cover_arbitrary_normative_extensions' in c52_decls,(52,'missing system-completeness independence declaration')
        kant=[g for g in c52.get('guidance_items',[]) if g.get('id')=='kant-normativity-bridge-critique']
        assert len(kant)==1 and kant[0].get('placement')=='after_proof',(52,'missing Kant guidance')
        assert kant[0].get('title')=='إشارة في نقد أصل الوجوب عند كانط',(52,'Kant guidance title')
        assert len(kant[0].get('paras',[]))>=8,(52,'Kant guidance too short')
        c52_obj={o['label']:o for o in c52.get('objections',[])}
        assert {'ض','ظ'}<=set(c52_obj),(52,'missing Kant/pragmatic objections')
        assert 'العقل العملي' in c52_obj['ض']['text'] and '٢٥–٣١' in c52_obj['ض']['reply'],(52,'practical reason objection drift')
        assert 'التبرير' in c52_obj['ظ']['text'] and 'أدائيا' in c52_obj['ظ']['text'] and '٤٣' in c52_obj['ظ']['reply'],(52,'performative contradiction objection drift')
        kant_units=kant[0].get('paras',[])+[c52_obj['ض']['text'],c52_obj['ض']['reply'],c52_obj['ظ']['text'],c52_obj['ظ']['reply']]
        kant_text=' '.join(kant_units)
        ai_stamps=('لذلك','وبذلك','ومن ثم','وعليه','ولهذا','ومن هنا','والحاصل','بعبارة أخرى','بمعنى آخر','في هذا السياق','تجدر الإشارة','في نهاية المطاف','يخضع للتقسيم نفسه','فيبقى أقصى ما ينتج')
        assert not any(x in kant_text for x in ai_stamps),(52,'AI-style transition stamp returned',[x for x in ai_stamps if x in kant_text])
        assert not re.search(r'(?:ليس|لا)\\s+[^،.؛]{0,80}\\s+(?:بل|وإنما)',kant_text),(52,'contrastive AI-style template returned')
        kant_openings=[' '.join(p.split()[:3]) for p in kant[0].get('paras',[]) if p.strip()]
        assert len(kant_openings)==len(set(kant_openings)),(52,'repeated Kant guidance opening',kant_openings)
        titles={c['number']:c['title'] for c in all_connections}
        assert titles[49]=='في استيفاء طرق اثبات عقل مغاير',titles[49]
        assert titles[50]=='في نفي وجود العقول الاخرى وحفظ الواقعية',titles[50]
        assert titles[52]=='في محافظه الحياد المعياري وتعيين موضع الجسر',titles[52]
        statuses={r['connection']:r['status'] for r in records}
        proved={'proved_from_prior_materials_and_explicit_definitions','proved_from_prior_results_no_new_substantive_definitions'}
        assert statuses[47] in proved and statuses[48] in proved and statuses[53] in proved,statuses
        assert statuses[49]=='partial_original_claims_open_56_57',statuses
        assert statuses[50]=='proof_blocked_by_individual_constitutive_differentiator',statuses
        assert statuses[51]=='partial_original_claim_64_open',statuses
        assert statuses[52]=='partial_original_claims_67_72_unclosed',statuses
        assert statuses[54]=='proved_instrumental_self_interest_specialization_non_normative',statuses
        expected_scopes=sum(len(c['fitch_scopes']) for s in spec['sections'] for c in s['connections'])+sum(len(o.get('fitch_scopes',[])) for o in obligations)
        fitch_row_total=len(fitch_row_keys)
        fitch_table_total=sum(1 for x in region if x.tag==W+'tbl' and (lambda q:q.get(W+'val') if q is not None else None)(x.find(W+'tblPr/'+W+'tblCaption'))==CAP)
        assert fitch_scope_total==expected_scopes and fitch_scope_total>=8,(fitch_scope_total,expected_scopes)
        assert fitch_row_total>0 and fitch_table_total>0,(fitch_row_total,fitch_table_total)
        assert objection_bold==0,objection_bold
        assert all('prelude_paras' not in c and 'clarification_paras' not in c for c in all_connections)
        counts=[len(c.get('guidance_items',[])) for c in all_connections]
        assert len(set(counts))>=2 and min(counts)==0 and max(counts)>0,(counts,'guidance must be selected dynamically rather than one-per-connection')
        assert spec.get('chapter_guidance',[])==[],('generated chapter guidance must stay out of book')
        expected_footnotes=sum(len(g.get('footnotes',[])) for g in spec.get('chapter_guidance',[]))+sum(len(g.get('footnotes',[])) for c in all_connections for g in c.get('guidance_items',[]))
        assert len(guidance_footnotes)==expected_footnotes,(len(guidance_footnotes),expected_footnotes)
        assert all(32000<=x<32100 for x in guidance_footnotes),guidance_footnotes
    report={'status':'verified_derived_ethics_connections','connections':numbers,'connection_count':len(numbers),'dialectical_obligations':obligation_records,
      'proof_steps':proof_total,'materials':material_total,'definitions':def_total,'objections':obj_total,'preserved_claims':claim_total,
      'fitch_scopes':fitch_scope_total,'fitch_rows':fitch_row_total,'fitch_tables':fitch_table_total,'objection_bold_paragraphs':objection_bold,
      'guidance_complete':True,'dynamic_guidance_counts':[r['guidance_items'] for r in records],
      'ethics_native_footnotes':len(guidance_footnotes),'chapter_axioms':0,'foundation_mode':spec['foundation_mode'],'legacy_reference_hits':0,
      'ontological_solipsism':spec['ontological_solipsism_status'],
      'objective_moral_status':spec['objective_moral_nihilism_status'],'religious_source_obligation_status':spec.get('religious_source_obligation_status'),
      'practical_egoism':spec['practical_egoism_status'],
      'original_claim_blockers':spec.get('proof_audit_blockers',[]),
      'book_facing_blockers':spec.get('book_facing_blockers',[]),
      'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()

# full ethics claim-level audit refresh
