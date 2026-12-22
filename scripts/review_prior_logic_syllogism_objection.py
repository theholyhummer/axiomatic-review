"""Exact reversible native-word overlay for one anonymous objection and an ordinary signal."""
from pathlib import Path
from lxml import etree as E
import json
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
A=W14+'paraId'; XS='{http://www.w3.org/XML/1998/namespace}'
SOURCE=Path(__file__).resolve().parents[1]/'review/prior-logic-syllogism-objection.json'

def load():return json.loads(SOURCE.read_text(encoding='utf-8'))
def q(x,t,**attrs):
    return E.SubElement(x,W+t,{W+k:str(v) for k,v in attrs.items()})
def paragraph(row):
    pid=row['para_id'];kind=row['kind']
    assert kind in {'body','signal-heading','signal-title'}
    head=kind!='body'
    p=E.Element(W+'p',{A:pid,W14+'textId':'77777777'},nsmap={'w':W[1:-1],'w14':W14[1:-1]})
    pp=q(p,'pPr');q(pp,'pStyle',val='Heading3' if head else 'Normal')
    if head:q(pp,'keepNext',val=1);q(pp,'keepLines',val=1)
    q(pp,'bidi',val=1);q(pp,'snapToGrid',val=0)
    q(pp,'spacing',before=90 if kind=='signal-heading' else 0,after=30 if head else 0,line=270 if head else 280,lineRule='auto')
    q(pp,'ind',firstLine=0,left=0,right=0);q(pp,'jc',val='center')
    q(pp,'outlineLvl',val=4 if kind=='signal-heading' else 5 if kind=='signal-title' else 9)
    r=q(p,'r');rp=q(r,'rPr')
    font='A Jannat LT' if head else 'Lotus Light';sz=30 if head else 28
    q(rp,'rFonts',ascii=font,cs=font,eastAsia=font,hAnsi=font)
    q(rp,'b',val=int(head));q(rp,'bCs',val=int(head));q(rp,'color',val='000000')
    q(rp,'sz',val=sz);q(rp,'szCs',val=sz);q(rp,'u',val='none');q(rp,'rtl',val=1);q(rp,'lang',bidi='ar-SA',val='ar-SA')
    t=q(r,'t');t.set(XS+'space','preserve');t.text=row['text']
    return p

def canon(p):return E.tostring(p,method='c14n',exclusive=True)
def unique(root,k):
    hits=[p for p in root.iter(W+'p') if p.get(A)==k]
    assert len(hits)==1,(k,len(hits))
    return hits[0]

def location(root,block):
    body=root.find(W+'body')
    after,before=[unique(root,block[k]) for k in ('after','before')]
    assert after.getparent() is body and before.getparent() is body
    if 'wrapper_tag' in block:
        # The same ordinary signal is anchored immediately before the existing
        # proof-explanation packet (late stage), or directly before the next
        # unit if the packet has already been stripped for source replay.
        prev=before.getprevious()
        if prev is not None and prev.tag==W+'sdt':
            tag=prev.find(W+'sdtPr/'+W+'tag')
            assert tag is not None and tag.get(W+'val')==block['wrapper_tag']
            before=prev
    return body,after,before

def apply_prior_logic_syllogism(root,*,reverse=False):
    d=load();ids=[];changed=[]
    for block in (d['objection'],d['signal']):
        rows=block['records'];keys=[r['para_id'] for r in rows]
        assert not set(ids)&set(keys);ids+=keys
        hits=[p for p in root.iter(W+'p') if p.get(A) in keys]
        # Early pipeline replay has unpacked proof-explanation paragraphs at
        # the unit boundary. Absence is an exact no-op for reverse replay;
        # placement is still verified strictly when any addition exists or
        # when installing after publish_proof_explanations restores packets.
        if reverse and not hits:continue
        body,after,before=location(root,block)
        exact=[paragraph(r) for r in rows]
        if hits:
            assert [p.get(A) for p in hits]==keys
            assert all(p.getparent() is body for p in hits)
            assert list(body)[body.index(after)+1:body.index(before)]==hits
            assert [canon(p) for p in hits]==[canon(p) for p in exact],('unexpected native paragraph form',keys)
            if reverse:
                for p in hits:body.remove(p)
                changed+=keys
        else:
            assert after.getnext() is before,('adjacency',block['after'],block['before'])
            if not reverse:
                i=body.index(before)
                for j,p in enumerate(exact):body.insert(i+j,p)
                changed+=keys
    return changed
