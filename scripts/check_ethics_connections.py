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
DIGITS=str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩')
INTERNAL={'المسلمات','التعريفات','البرهان','ملحق اعتراضات','ملحوظات وتنبيهات'}
FORBIDDEN_HEADS={'الاعتراضات والردود','ملحق الاعتراضات','البرهان الاول','البرهان الثاني','ملحق'}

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
        for tag in ('b','bCs'):
            b=rp.find(W+tag)
            if b is not None:vals.append(b.get(W+'val'))
    return any(v in {'1','true','on'} for v in vals)
def active_edges(c):
    b=c.find(W+'tcPr/'+W+'tcBorders')
    return set() if b is None else {E.QName(x).localname for x in b if x.get(W+'val')=='single'}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('docx',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    spec=json.loads((ROOT/'review/ethics-connections.json').read_text(encoding='utf-8'))
    with ZipFile(a.docx) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True));body=root.find(W+'body');children=list(body)
        ci=next(i for i,x in enumerate(children) if pid(x)==CHAPTER_PID)
        si=next(i for i,x in enumerate(children) if pid(x)==SUBTITLE_PID)
        ei=next(i for i,x in enumerate(children) if pid(x)==END_PID)
        assert ci<si<ei
        region=children[si+1:ei]
        flat=[p for x in region for p in x.iter(W+'p') if txt(p)]
        all_text='\n'.join(txt(p) for p in flat)
        for stale in spec['forbidden_legacy_refs']:
            assert stale not in all_text,(stale,[t for t in all_text.splitlines() if stale in t][:10])
        actual=[txt(p) for p in flat if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(p))]
        expected=[f'الوصل {ar(n)}' for n in range(47,57)]
        assert actual==expected,(actual,expected)
        badheads=[t for t in all_text.splitlines() if t in FORBIDDEN_HEADS]
        assert not badheads,badheads

        proof_total=asm_total=def_total=obj_total=note_total=prelude_total=clar_total=0
        expected_fitch_rows=0;expected_openings=0;records=[]
        for sec in spec['sections']:
            for conn in sec['connections']:
                n=conn['number'];heading=f'الوصل {ar(n)}'
                idx=next(i for i,p in enumerate(flat) if txt(p)==heading)
                next_idx=next((i for i in range(idx+1,len(flat)) if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(flat[i]))),len(flat))
                block=flat[idx:next_idx];bt=[txt(p) for p in block]
                ordered=['تمهيد','المسلمات','التعريفات','البرهان','ملحق اعتراضات','إشارة - توضيح','ملحوظات وتنبيهات']
                poss=[bt.index(x) for x in ordered]
                assert poss==sorted(poss),(n,poss,ordered)

                unit=next(p for p in block if txt(p)==heading)
                title=next(p for p in block if txt(p)==conn['title'])
                assert style(unit)=='Heading3' and style(title)=='Heading3',(n,style(unit),style(title))
                for h in ['تمهيد','إشارة - توضيح']:
                    p=next(p for p in block if txt(p)==h)
                    assert style(p)=='Heading3',(n,h,style(p))
                for h in INTERNAL:
                    p=next(p for p in block if txt(p)==h)
                    assert style(p)=='Normal',(n,h,style(p))
                    assert not bold(p),(n,h,'internal heading must be normal nonbold')

                preludes=conn.get('prelude_paras',[])
                clarifications=conn.get('clarification_paras',[])
                assert len(preludes)>=1 and len(clarifications)>=1,(n,'missing independent guidance')
                for q in preludes:assert bt.count(q)==1,(n,'prelude',q)
                for q in clarifications:assert bt.count(q)==1,(n,'clarification',q)
                for m in conn['assumptions']:assert bt.count(m)==1,(n,'assumption',m)
                for d in conn['definitions']:assert bt.count(d)==1,(n,'definition',d)

                expected_rows=[]
                structural=('نثبت ','نبدأ ','ننتقل ','نختبر ','المطلوب ','يبقى ','نسمي ','كوّن ','خذ ','نأخذ ')
                for row in conn['proof']:
                    rendered=f"{ar(row['n'])} {row['text']}"
                    assert bt.count(rendered)==1,(n,row['n'],bt.count(rendered))
                    expected_rows.append(rendered)
                    if row.get('kind')=='assumption':
                        assert row['text'].startswith('لنفرض'),(n,row['n'],'Fitch assumption not explicit')
                    elif not row['text'].startswith(structural):
                        assert '(' in row['text'] and ')' in row['text'],(n,row['n'],'missing immediate support',row['text'])
                found=[t for t in bt if t in expected_rows]
                assert found==expected_rows,(n,'proof order')
                nums=[x['n'] for x in conn['proof']]
                assert nums==list(range(1,len(nums)+1)),(n,'noncontinuous numbering',nums)
                assert len(conn['proof'])>=34,(n,'proof below rebuilt standard',len(conn['proof']))

                for o in conn['objections']:
                    assert bt.count(f"اعتراض {o['label']}: {o['text']}")==1,(n,o['label'],'objection')
                    assert bt.count(f"الجواب: {o['reply']}")==1,(n,o['label'],'reply')
                for note in conn.get('notes',[]):assert bt.count(note)==1,(n,'note',note)

                covered=set()
                for a0,z0 in conn['fitch_scopes']:
                    assert 1<=a0<z0<=len(conn['proof'])+1,(n,a0,z0)
                    opener=conn['proof'][a0-1]
                    assert opener.get('kind')=='assumption' and opener['text'].startswith('لنفرض'),(n,'bad Fitch opener',a0,opener)
                    covered.update(range(a0,z0));expected_openings+=1
                expected_fitch_rows+=len(covered)

                proof_total+=len(conn['proof']);asm_total+=len(conn['assumptions']);def_total+=len(conn['definitions'])
                obj_total+=len(conn['objections']);note_total+=len(conn.get('notes',[]))
                prelude_total+=len(preludes);clar_total+=len(clarifications)
                records.append({'connection':n,'status':conn['status'],'proof_steps':len(conn['proof']),
                  'assumptions':len(conn['assumptions']),'definitions':len(conn['definitions']),
                  'objections':len(conn['objections']),'fitch_scopes':conn['fitch_scopes']})

        assert proof_total==366,proof_total
        assert asm_total==60,asm_total
        assert def_total==44,def_total
        assert obj_total==75,obj_total
        assert prelude_total==20 and clar_total==20,(prelude_total,clar_total)
        assert spec['ontological_solipsism_status']=='open_not_derived_from_current_premises'
        assert spec['objective_moral_nihilism_status']=='open_without_exhaustive_normative_source_proof'
        statuses={r['connection']:r['status'] for r in records}
        assert statuses[50]=='closed'
        assert statuses[51]=='open_ontic_uniqueness'
        assert statuses[55]=='closed_relative_open_exhaustiveness'

        tables=[x for x in region if x.tag==W+'tbl' and f.cap(x)==CAP]
        rail_rows=opening_rows=0
        for t in tables:
            borders=t.find(W+'tblPr/'+W+'tblBorders')
            assert borders is not None and all(x.get(W+'val')=='nil' for x in borders)
            for tr in t.findall(W+'tr'):
                cells=tr.findall(W+'tc');assert len(cells)>=2
                p=cells[-1].find(W+'p');assert p is not None
                rail_rows+=1
                for j,c in enumerate(cells[:-1]):
                    assert 'right' in active_edges(c),(txt(p),j,active_edges(c))
                if 'bottom' in active_edges(cells[-1]):opening_rows+=1
        assert rail_rows==expected_fitch_rows,(rail_rows,expected_fitch_rows)
        assert opening_rows==expected_openings,(opening_rows,expected_openings)

        for bad in ['countermodel','حالة المراجعة','موضع التحقيق','يحتاج إلى برهان مستقل','إقامة برهان مستقل']:
            assert bad not in all_text,(bad,[x for x in all_text.splitlines() if bad in x][:5])
        assert pid(children[ei])==END_PID

    report={'status':'verified_ethics_agents_rebuild','connections':list(range(47,57)),
      'proof_steps':proof_total,'explicit_assumptions':asm_total,'definitions':def_total,
      'objections':obj_total,'prelude_paragraphs':prelude_total,'clarification_paragraphs':clar_total,
      'notes':note_total,'fitch_tables':len(tables),'fitch_rows':rail_rows,
      'fitch_opening_rows':opening_rows,'legacy_reference_hits':0,
      'internal_headings_normal_nonbold':True,'objection_appendix_heading':'ملحق اعتراضات',
      'connection_50_status':'closed_nonentailment',
      'connection_51_status':'open_ontic_uniqueness',
      'connection_55_status':'closed_relative_open_exhaustiveness',
      'ontological_solipsism':'not_derived',
      'global_moral_nihilism':'not_derived_without_exhaustiveness',
      'terminal_section_anchor_preserved':True,
      'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
