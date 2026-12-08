#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import argparse,json,hashlib,re,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import continuous_fitch as f

ROOT=Path(__file__).resolve().parents[1]
W=f.W;P=f.P
DOC='word/document.xml';CHAPTER_PID='7E455330';SUBTITLE_PID='0983184C';END_PID='18BD28BE'
CAP='EthicsFitch';DIGITS=str.maketrans('0123456789','٠١٢٣٤٥٦٧٨٩')
REV_DIGITS=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')

def txt(x):return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def pid(x):return x.get(P) if x.tag==W+'p' else None
def style(x):
    p=x if x.tag==W+'p' else None
    if p is None:return None
    q=p.find(W+'pPr/'+W+'pStyle');return q.get(W+'val') if q is not None else None
def ar(n):return str(n).translate(DIGITS)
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
        all_text='\n'.join(txt(x) for x in region if txt(x))
        # No legacy references are permitted in the rebuilt ethics chapter.
        for stale in spec['forbidden_legacy_refs']:
            assert stale not in all_text,(stale,[t for t in all_text.splitlines() if stale in t][:5])
        expected=[f"الوصل {ar(i)}" for i in range(47,57)]
        actual=[txt(p) for x in region for p in x.iter(W+'p') if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(p))]
        assert actual==expected,(actual,expected)
        # References to earlier propositions are permitted; only ethics unit
        # headings themselves must remain connections rather than propositions.
        proposition_heading=[t for t in all_text.splitlines() if re.fullmatch(r'القضي[ةه]\s+[٠-٩0-9]+',t.strip())]
        assert not proposition_heading,proposition_heading
        records=[];proof_total=0;obj_total=0;asm_total=0
        # Every connection must contain full apparatus, not a short note.
        for sec in spec['sections']:
            for conn in sec['connections']:
                num=conn['number'];heading=f"الوصل {ar(num)}"
                # Locate exact heading among direct/descendant paragraphs.
                flat=[p for x in region for p in x.iter(W+'p') if txt(p)]
                idx=next(i for i,p in enumerate(flat) if txt(p)==heading)
                next_idx=next((i for i in range(idx+1,len(flat)) if re.fullmatch(r'الوصل\s+[٠-٩0-9]+',txt(flat[i]))),len(flat))
                block=flat[idx:next_idx];bt=[txt(p) for p in block]
                for required in ['تمهيد','المسلمات','البرهان','الاعتراضات والردود','إشارة - توضيح']:
                    assert required in bt,(num,required)
                assert 'تمهيد واشارة' not in bt and 'تمهيد وإشارة' not in bt
                assert conn['title'] in bt,(num,conn['title'])
                assert len(conn['proof'])>=16,(num,len(conn['proof']))
                assert len(conn['assumptions'])>=3,(num,len(conn['assumptions']))
                assert len(conn['objections'])>=3,(num,len(conn['objections']))
                for m in conn['assumptions']:assert m in bt,(num,'assumption',m)
                for o in conn['objections']:
                    assert f"اعتراض {o['label']}: {o['text']}" in bt,(num,o['label'])
                    assert f"الجواب: {o['reply']}" in bt,(num,o['label'],'reply')
                assert conn['clarification'] in bt,(num,'clarification')
                for x in conn.get('appendix',[]):assert x in bt,(num,'appendix',x)
                # Every numbered proof step appears exactly once and preserves order.
                found=[]
                expected_rows=[]
                for row in conn['proof']:
                    s=f"{ar(row['n'])} {row['text']}";expected_rows.append(s)
                    assert bt.count(s)==1,(num,row['n'],bt.count(s))
                for t in bt:
                    m=re.match(r'^([٠-٩0-9]+)\s+',t)
                    if m and t in expected_rows:found.append(t)
                assert found==expected_rows,(num,'proof order')
                proof_total+=len(conn['proof']);asm_total+=len(conn['assumptions']);obj_total+=len(conn['objections'])
        # Validate every native Fitch carrier in the ethics region.
        tables=[x for x in region if x.tag==W+'tbl' and f.cap(x)==CAP]
        assert tables, 'no EthicsFitch tables'
        rail_rows=0;opening_rows=0
        for t in tables:
            borders=t.find(W+'tblPr/'+W+'tblBorders')
            assert borders is not None and all(x.get(W+'val')=='nil' for x in borders)
            for tr in t.findall(W+'tr'):
                cells=tr.findall(W+'tc');assert len(cells)>=2
                p=cells[-1].find(W+'p');assert p is not None
                rail_rows+=1
                # Rail cells carry right edges; opening row additionally has bottom rule at the inner boundary.
                for j,c in enumerate(cells[:-1]):
                    assert 'right' in active_edges(c),(txt(p),j,active_edges(c))
                if 'bottom' in active_edges(cells[-1]):opening_rows+=1
        assert rail_rows>=80,rail_rows
        assert opening_rows>=15,opening_rows
        # Critical logical status: connection 50 must remain explicitly open ontologically.
        c50=next(c for s in spec['sections'] for c in s['connections'] if c['number']==50)
        assert c50['status']=='conditional_open'
        c50_text=' '.join([c50['prelude'],*c50['assumptions'],*(x['text'] for x in c50['proof']),c50['clarification'],*c50.get('appendix',[])])
        for phrase in ['غير مبرهن','لا يثبت الانفراد الوجودي','محتاجا مبرهنة مستقلة']:
            assert phrase in c50_text,phrase
        assert pid(children[ei])==END_PID
    report={'status':'verified_full_ethics_proofs','connections':list(range(47,57)),'connection_count':10,
      'proof_steps':proof_total,'explicit_assumptions':asm_total,'objections':obj_total,'fitch_tables':len(tables),
      'fitch_rows':rail_rows,'fitch_opening_rows':opening_rows,'legacy_reference_hits':0,
      'merged_guidance_titles':0,'connection_50_ontological_status':'conditional_open',
      'terminal_section_anchor_preserved':True,'sha256':hashlib.sha256(a.docx.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
