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
CAP='EthicsFitch';DIGITS=str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩');REV=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')
INTERNAL={'المسلمات','التعريفات','البرهان','ملحق الاعتراضات','ملحوظات وتنبيهات'}
FORBIDDEN_HEADS={'الاعتراضات والردود','البرهان الاول','البرهان الثاني','ملحق'}

def txt(x):return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def pid(x):return x.get(P) if x.tag==W+'p' else None
def ar(n):return str(n).translate(DIGITS)
def style(p):
    q=p.find(W+'pPr/'+W+'pStyle');return q.get(W+'val') if q is not None else None
def bold(p):
    vals=[]
    for r in p.iter(W+'r'):
        rp=r.find(W+'rPr')
        if rp is None:continue
        b=rp.find(W+'b');bc=rp.find(W+'bCs')
        vals.extend([x.get(W+'val') for x in (b,bc) if x is not None])
    return any(v in {'1','true','on'} for v in vals)
def active_edges(c):
    b=c.find(W+'tcPr/'+W+'tcBorders')
    return set() if b is None else {E.QName(x).localname for x in b if x.get(W+'val')=='single'}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('docx',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    spec=json.loads((ROOT/'review/ethics-connections.json').read_text(encoding='utf-8'))
    with ZipFile(a.docx) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True));body=root.find(W+'body');children=list(body)
        ci=next(i for i,x in enumerate(children) if pid(x)==CHAPTER_PID);si=next(i for i,x in enumerate(children) if pid(x)==SUBTITLE_PID);ei=next(i for i,x in enumerate(children) if pid(x)==END_PID);assert ci<si<ei
        region=children[si+1:ei];flat=[p for x in region for p in x.iter(W+'p') if txt(p)]
        all_text='\n'.join(txt(p) for p in flat)
        for stale in spec['forbidden_legacy_refs']:assert stale not in all_text,(stale,[t for t in all_text.splitlines() if stale in t][:10])
        actual=[txt(p) for p in flat if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(p))]
        expected=[f'الوصل {ar(n)}' for n in range(47,57)];assert actual==expected,(actual,expected)
        assert not [t for t in all_text.splitlines() if t in FORBIDDEN_HEADS],[t for t in all_text.splitlines() if t in FORBIDDEN_HEADS]
        proof_total=asm_total=def_total=obj_total=note_total=0;records=[];expected_fitch_rows=expected_openings=0
        for sec in spec['sections']:
            for conn in sec['connections']:
                n=conn['number'];heading=f'الوصل {ar(n)}';idx=next(i for i,p in enumerate(flat) if txt(p)==heading)
                next_idx=next((i for i in range(idx+1,len(flat)) if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(flat[i]))),len(flat))
                block=flat[idx:next_idx];bt=[txt(p) for p in block]
                # Exact AGENTS order.
                ordered=['تمهيد','المسلمات','التعريفات','البرهان','ملحق الاعتراضات','إشارة - توضيح','ملحوظات وتنبيهات']
                poss=[bt.index(x) for x in ordered]
                assert poss==sorted(poss),(n,poss,ordered)
                for h in INTERNAL:
                    p=next(p for p in block if txt(p)==h)
                    assert style(p)=='Normal',(n,h,style(p));assert not bold(p),(n,h,'internal heading must not be bold')
                for h in ['تمهيد','إشارة - توضيح']:
                    p=next(p for p in block if txt(p)==h);assert style(p)=='Heading3',(n,h,style(p))
                unit=next(p for p in block if txt(p)==heading);title=next(p for p in block if txt(p)==conn['title'])
                assert style(unit)=='Heading3' and style(title)=='Heading3',(n,style(unit),style(title))
                for q in conn.get('prelude_paras',[]):assert bt.count(q)==1,(n,'prelude',q)
                assert conn.get('prelude_paras'),(n,'empty prelude')
                for m in conn['assumptions']:assert bt.count(m)==1,(n,'assumption',m)
                for d in conn['definitions']:assert bt.count(d)==1,(n,'definition',d)
                expected_rows=[]
                for row in conn['proof']:
                    s=f"{ar(row['n'])} {row['text']}";assert bt.count(s)==1,(n,row['n'],bt.count(s));expected_rows.append(s)
                    # Temporary hypotheses are explicitly marked. Inferential
                    # transitions must carry their immediate support; purely
                    # organizational lines are exempt and checked by position.
                    if row.get('kind')=='assumption':
                        assert row['text'].startswith('لنفرض'),(n,row['n'],'assumption text')
                    else:
                        structural=('نثبت ','نبدأ ','ننتقل ','نختبر ','المطلوب ','يبقى ','نسمي ','كوّن ','خذ ')
                        if not row['text'].startswith(structural):
                            assert '(' in row['text'] and ')' in row['text'],(n,row['n'],'missing direct support',row['text'])
                found=[t for t in bt if t in expected_rows];assert found==expected_rows,(n,'proof order')
                nums=[x['n'] for x in conn['proof']];assert nums==list(range(1,len(nums)+1)),(n,'noncontinuous numbering',nums)
                assert len(conn['proof'])>=24,(n,'shallow proof',len(conn['proof']))
                for o in conn['objections']:
                    assert bt.count(f"اعتراض {o['label']}: {o['text']}")==1,(n,o['label'],'objection')
                    assert bt.count(f"الجواب: {o['reply']}")==1,(n,o['label'],'reply')
                for note in conn.get('notes',[]):assert bt.count(note)==1,(n,'note',note)
                for q in conn.get('clarification_paras',[]):assert bt.count(q)==1,(n,'clarification',q)
                assert conn.get('clarification_paras'),(n,'empty clarification')
                # Scope starts must be genuine temporary hypotheses and ranges lie within proof.
                for a0,z0 in conn['fitch_scopes']:
                    assert 1<=a0<z0<=len(conn['proof'])+1,(n,a0,z0)
                    assert conn['proof'][a0-1]['text'].startswith('لنفرض'),(n,'bad Fitch opener',a0,conn['proof'][a0-1]['text'])
                    expected_openings+=1;expected_fitch_rows+=z0-a0
                proof_total+=len(conn['proof']);asm_total+=len(conn['assumptions']);def_total+=len(conn['definitions']);obj_total+=len(conn['objections']);note_total+=len(conn.get('notes',[]))
                records.append({'connection':n,'status':conn['status'],'proof_steps':len(conn['proof']),'assumptions':len(conn['assumptions']),'definitions':len(conn['definitions']),'objections':len(conn['objections']),'fitch_scopes':conn['fitch_scopes']})
        c50=next(c for s in spec['sections'] for c in s['connections'] if c['number']==50)
        c51=next(c for s in spec['sections'] for c in s['connections'] if c['number']==51)
        c55=next(c for s in spec['sections'] for c in s['connections'] if c['number']==55)
        assert c50['status']=='closed',c50['status']
        assert c51['status']=='open_ontic_uniqueness',c51['status']
        assert c55['status']=='closed_relative_open_exhaustiveness',c55['status']
        c51text=' '.join([*c51.get('prelude_paras',[]),*c51['assumptions'],*c51['definitions'],*(r['text'] for r in c51['proof']),*(o['text']+' '+o['reply'] for o in c51['objections']),*c51['notes'],*c51.get('clarification_paras',[])])
        for phrase in ['دعوى الانفراد الوجودي مفتوحة','لا تُستعمل مقدمة في باب الأخلاق','لا تمنحه أناوية وجودية']:
            assert phrase in c51text,(phrase,c51text)
        c55text=' '.join([*c55.get('prelude_paras',[]),*c55['assumptions'],*c55['definitions'],*(r['text'] for r in c55['proof']),*(o['text']+' '+o['reply'] for o in c55['objections']),*c55['notes'],*c55.get('clarification_paras',[])])
        for phrase in ['تبقى الدعوى العالمية مفتوحة','نفي كفاية الأصول المفحوصة','نفي إمكان كل إلزام موضوعي']:
            assert phrase in c55text,(phrase,c55text)
        # Validate native Fitch carriers exactly against declared scope cardinality.
        tables=[x for x in region if x.tag==W+'tbl' and f.cap(x)==CAP];rail_rows=opening_rows=0
        for t in tables:
            borders=t.find(W+'tblPr/'+W+'tblBorders');assert borders is not None and all(x.get(W+'val')=='nil' for x in borders)
            for tr in t.findall(W+'tr'):
                cells=tr.findall(W+'tc');assert len(cells)>=2
                p=cells[-1].find(W+'p');assert p is not None;rail_rows+=1
                for j,c in enumerate(cells[:-1]):assert 'right' in active_edges(c),(txt(p),j,active_edges(c))
                if 'bottom' in active_edges(cells[-1]):opening_rows+=1
        assert rail_rows==expected_fitch_rows,(rail_rows,expected_fitch_rows)
        assert opening_rows==expected_openings,(opening_rows,expected_openings)
        # No reviewer-only countermodel labels in authored Word prose.
        for bad in ['نموذج مضاد','countermodel','حالة المراجعة','موضع التحقيق']:
            assert bad not in all_text,(bad,[x for x in all_text.splitlines() if bad in x][:5])
        assert pid(children[ei])==END_PID
    report={'status':'verified_ethics_agents_structure','connections':list(range(47,57)),'proof_steps':proof_total,'explicit_assumptions':asm_total,'definitions':def_total,'objections':obj_total,'notes':note_total,
      'fitch_tables':len(tables),'fitch_rows':rail_rows,'fitch_opening_rows':opening_rows,'legacy_reference_hits':0,'internal_headings_normal_nonbold':True,
      'objection_appendix_heading':'ملحق الاعتراضات','connection_50_status':'closed_nonentailment','connection_51_status':'open_ontic_uniqueness','connection_55_status':'closed_relative_open_exhaustiveness','terminal_section_anchor_preserved':True,'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
