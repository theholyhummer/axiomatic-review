"""The ordinary Q8 author-requested signal, outside the proof explanation."""
import json
from pathlib import Path
from lxml import etree as E

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
A=W14+'paraId'
SOURCE=Path(__file__).resolve().parents[1]/'review/ibn-taymiyya-genus-differentia-signal.json'
OWNER='51048D67'
PACKET='77E90100'

def load():
    return json.loads(SOURCE.read_text(encoding='utf-8'))

def elem(parent,tag,**values):
    return E.SubElement(parent,W+tag,{W+k:str(v) for k,v in values.items()})

def build(record):
    heading=record['kind']=='heading'
    assert heading or record['kind']=='body'
    p=E.Element(W+'p',{A:record['id'],W14+'textId':'77777777'},nsmap={'w':W[1:-1],'w14':W14[1:-1]})
    pp=elem(p,'pPr');elem(pp,'pStyle',val='Heading3' if heading else 'Normal')
    if heading:
        elem(pp,'keepNext',val='1');elem(pp,'keepLines',val='1');elem(pp,'pageBreakBefore',val='0')
    elem(pp,'bidi',val='1');elem(pp,'snapToGrid',val='0')
    elem(pp,'spacing',before='90' if heading else '0',after='30' if heading else '0',line='270' if heading else '280',lineRule='auto')
    elem(pp,'ind',left='0',right='0',firstLine='0');elem(pp,'jc',val='center')
    elem(pp,'outlineLvl',val='2' if heading else '9')
    r=elem(p,'r');rp=elem(r,'rPr')
    f='A Jannat LT' if heading else 'Lotus Light'
    elem(rp,'rFonts',ascii=f,hAnsi=f,eastAsia=f,cs=f)
    elem(rp,'b',val='1' if heading else '0');elem(rp,'bCs',val='1' if heading else '0')
    elem(rp,'sz',val='30' if heading else '28');elem(rp,'szCs',val='30' if heading else '28')
    elem(rp,'rtl',val='1');elem(rp,'lang',bidi='ar-SA',val='ar-SA')
    elem(r,'t').text=record['text']
    return p

def c14n(p):
    return E.tostring(p,method='c14n',exclusive=True)

def is_wrapper(p):
    return p is not None and p.tag==W+'sdt' and any(x.get(A)==PACKET for x in p.iter(W+'p'))

def exact_nodes(body):
    """Allow absence on the canonical pre-overlay stage; reject partial, edited or misplaced signal."""
    d=load();records=d['paragraphs'];ids=[r['id'] for r in records]
    allp=[p for p in body.iter(W+'p') if p.get(A) in ids]
    if not allp:return []
    assert [p.get(A) for p in allp]==ids, 'unexpected ordinary Q8 signal inventory'
    assert all(p.getparent() is body and c14n(p)==c14n(build(r)) for p,r in zip(allp,records)), 'ordinary Q8 signal content or geometry drift'
    assert body[body.index(allp[0]):body.index(allp[-1])+1]==allp,'ordinary Q8 signal interrupted'
    prev=allp[0].getprevious();after=allp[-1].getnext()
    assert prev is not None and prev.get(A)==d['after'],'ordinary Q8 signal origin moved'
    assert is_wrapper(after) or (after is not None and after.get(A)==d['before']),'ordinary Q8 signal successor moved'
    if is_wrapper(after):
        assert after.getnext() is not None and after.getnext().get(A)==d['before']
    return allp

def apply_signal(root,*,reverse=False):
    d=load();body=root.find(W+'body');rows=exact_nodes(body)
    if rows:
        if reverse:
            for p in rows:body.remove(p)
            return len(rows)
        return 0
    if reverse:return 0
    left=[p for p in body if p.get(A)==d['after']]
    right=[p for p in body if p.get(A)==d['before']]
    assert len(left)==len(right)==1
    # The ordinary note precedes the existing whole-unit proof explanation.
    assert is_wrapper(left[0].getnext()) and left[0].getnext().getnext() is right[0], 'Q8–Q9 transition drift'
    location=body.index(left[0])+1
    for i,record in enumerate(d['paragraphs']):body.insert(location+i,build(record))
    assert len(exact_nodes(body))==len(d['paragraphs'])
    return len(d['paragraphs'])
