#!/usr/bin/env python3
"""Insert reviewed Qabli 4 transition chapter before Qabli 5; retain all prior anchors."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
import re,json
from xml.etree import ElementTree as ET
from apply_arabic_layout import tx
from apply_verified_edits import source_paragraphs
from polish_preliminary_prose import equivalent
ROOT=Path(__file__).resolve().parents[1]
MANUSCRIPT=ROOT/'review/preliminaries-four-transition-general-manuscript.md'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
START='76E30000'
ANCHOR='58E6B043'
def plain(p):return ''.join(t.text or '' for t in p.iter(W+'t'))
def visible_equivalent(root,p,expected):
    if equivalent(plain(p),expected):return True
    m=re.fullmatch(r'([٠-٩0-9]+)\s+(.+)',expected)
    if not m or not equivalent(plain(p),m.group(2)):return False
    parent={c:q for q in root.iter() for c in q}
    node=p
    while node is not None and node.tag!=W+'tr':node=parent.get(node)
    if node is None:return False
    cells=node.findall(W+'tc')
    if not cells:return False
    number=''.join(t.text or '' for t in cells[0].iter(W+'t')).strip()
    return number==m.group(1)
def render():
    expected={};blocks=[];heading_ids=set()
    def para(t,heading=False,keep=False,identifier=None):
        k=identifier or f'{0x76E30000+len(expected):08X}'
        assert k not in expected
        expected[k]=t
        if heading:heading_ids.add(k)
        style='Heading3' if heading else 'Normal'
        pr=f'<w:pStyle w:val="{style}"/>'+('<w:keepNext/><w:keepLines/>' if heading or keep else '')+'<w:bidi/><w:snapToGrid w:val="0"/><w:spacing w:before="'+('100' if heading else '0')+'" w:after="80" w:line="280" w:lineRule="auto"/><w:jc w:val="center"/>'
        pr+='<w:outlineLvl w:val="'+('2' if heading else '9')+'"/>'
        blocks.append(f'<w:p w14:paraId="{k}" w14:textId="77777777"><w:pPr>{pr}</w:pPr>'+tx(t,18 if heading else 16,heading)+'</w:p>')
    for line in MANUSCRIPT.read_text(encoding='utf-8').splitlines():
        t=line.strip().replace('**','')
        if t=='## سجل التحقيق خارج المتن':break
        if not t or t.startswith('المقابلة'):continue
        if t.startswith('#'):
            marks,_,t=t.partition(' ')
            match=re.fullmatch(r'(المبرهنة\s+[٠-٩0-9]+)\s*:\s*(.+)',t)
            if match:
                para(match.group(1),keep=True)
                para(match.group(2),keep=True,identifier=f'{0x76E40000+len(expected):08X}')
            else:
                if t=='الدعوى الأصلية المحفوظة':t='المطلوب'
                para(t,heading=marks=='#' or t=='تمهيد',keep=True)
        else:para(t)
    assert expected[START]=='قبلي ٤ — انتظام الانتقال البرهاني'
    assert sum(t=='إشارة - توضيح' for t in expected.values())==1
    assert any(t.startswith('اعتراض ز:') for t in expected.values())
    return ''.join(blocks).encode(),expected,heading_ids
def patch(path):
    with ZipFile(path) as z:old=z.read(DOC)
    r=ET.fromstring(old);prior={p.get(W14+'paraId'):p for p in r.iter(W+'p') if W14+'paraId' in p.attrib}
    raw,expected,heads=render()
    def check(doc):
        rr=ET.fromstring(doc);ps={p.get(W14+'paraId'):p for p in rr.iter(W+'p') if W14+'paraId' in p.attrib}
        body=[p.get(W14+'paraId') for p in rr.find(W+'body').iter(W+'p') if p.get(W14+'paraId')]
        i=body.index(START);j=body.index(ANCHOR)
        # The section prelude immediately before Qabli 5 is owned by
        # the chapter-zero section generator, not by Qabli 4.
        sections=json.loads((ROOT/'review/chapter-zero-sections.json').read_text(encoding='utf-8'))['sections']
        matches=[(n,s) for n,s in enumerate(sections) if s['anchor']==ANCHOR]
        assert len(matches)==1,matches
        n,section=matches[0]
        base=0x200+n*0x20
        prelude=[f'6C0E{base+k:04X}' for k in range(2+len(section['paragraphs']))]
        actual=body[i:j]
        authored=list(expected)
        if actual!=authored:
            # A previously generated Qabli-transition proof signal may already
            # sit between the authored transition chapter and the section
            # prelude.  It is owned by apply_preliminaries_proof_signals.py,
            # which canonically replaces the whole block later in this
            # workflow.  Accept only that reserved identity range here.
            assert actual[:len(authored)]==authored,(i,j,actual,authored,prelude)
            assert len(actual)>=len(authored)+len(prelude),(i,j,actual,authored,prelude)
            assert actual[-len(prelude):]==prelude,(i,j,actual,authored,prelude)
            middle=actual[len(authored):-len(prelude)]
            allowed_signal={f'{x:08X}' for x in range(0x76EB0080,0x76EB00A0)}
            assert all(k in allowed_signal for k in middle),(middle,sorted(allowed_signal))
            assert middle==sorted(middle,key=lambda k:int(k,16)),middle
            assert len(middle)==len(set(middle)),middle
            direct=list(rr.find(W+'body'))
            for k in prelude:
                assert ps[k] in direct,('section paragraph not body-owned',k)
            for k in middle:
                assert ps[k] in direct,('proof-signal paragraph not body-owned',k)
            assert plain(ps[prelude[0]]).strip()==section['title'],prelude[0]
            assert plain(ps[prelude[1]]).strip()=='تمهيد',prelude[1]
            for k,style in zip(prelude,['Heading2','Heading3']+['Normal']*len(section['paragraphs'])):
                assert ps[k].find(W+'pPr/'+W+'pStyle').get(W+'val')==style,k
                assert ps[k].find(W+'pPr/'+W+'bidi') is not None,k
                assert plain(ps[k]).strip(),k
        assert len(set(body))==len(body),'duplicate paragraph identity'
        for k,t in expected.items():
            assert visible_equivalent(rr,ps[k],t),k
            actual_style=ps[k].find(W+'pPr/'+W+'pStyle').get(W+'val')
            # Accept the old style during migration only. The final layout pass
            # enforces Normal and explicit non-bold weight for every such title.
            assert actual_style==('Heading3' if k in heads else 'Normal') or (k.startswith('76E4') and actual_style=='Heading3'),k
            assert ps[k].find(W+'pPr/'+W+'bidi') is not None
        return ps
    if START in prior:
        migration=json.loads((ROOT/'review/transition-division-migration.json').read_text(encoding='utf-8'))
        changes=[]
        for k,item in migration.items():
            assert expected[k]==item['new'],k
            if visible_equivalent(r,prior[k],item['new']):continue
            assert visible_equivalent(r,prior[k],item['old']),k
            changes.append(k)
        if not changes:
            check(old);print('Transition chapter matches source, objection and Heading3 explanation.');return
        loc=source_paragraphs(old,set(changes))
        # Replace only specifically verified old paragraphs; retain their IDs.
        rendered=ET.fromstring(b'<w:body xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main" xmlns:w14="http://schemas.microsoft.com/office/word/2010/wordml">'+raw+b'</w:body>')
        newparas={p.get(W14+'paraId'):p for p in rendered}
        for k in sorted(changes,key=lambda x:loc[x].start,reverse=True):
            # Use original XML prefix declarations and the exact rendered fragment.
            frag=next(x for x in raw.split(b'</w:p>') if b'w14:paraId="'+k.encode()+b'"' in x)+b'</w:p>'
            old=old[:loc[k].start]+frag+old[loc[k].stop:]
        check(old)
        tmp=path.with_suffix('.division.tmp')
        with ZipFile(path) as z,ZipFile(tmp,'w') as out:
            out.comment=z.comment
            for item in z.infolist():out.writestr(copy(item),old if item.filename==DOC else z.read(item.filename))
        with ZipFile(tmp) as out:assert out.testzip() is None
        tmp.replace(path)
        print('Verified concrete division witnesses, migrated existing paragraphs:',len(changes))
        return
    assert not set(expected)&set(prior)
    loc=source_paragraphs(old,{ANCHOR})[ANCHOR]
    new=old[:loc.start]+raw+old[loc.start:]
    ps=check(new)
    assert set(ps)==set(prior)|set(expected)
    assert [k for k in ps if k in prior]==list(prior)
    assert all(ET.tostring(p)==ET.tostring(ps[k]) for k,p in prior.items())
    tmp=path.with_suffix('.transition.tmp')
    with ZipFile(path) as z,ZipFile(tmp,'w') as out:
        out.comment=z.comment
        for item in z.infolist():out.writestr(copy(item),new if item.filename==DOC else z.read(item.filename))
    with ZipFile(path) as z,ZipFile(tmp) as out:
        assert out.testzip() is None and z.namelist()==out.namelist()
        assert all(z.read(k)==out.read(k) for k in z.namelist() if k!=DOC)
    tmp.replace(path)
    print('Verified Qabli 4 transition before Qabli 5:',len(expected),'paragraphs;',len(heads),'Heading3 titles; objection Z; independent explanation; preserved prior paragraphs and package parts.')


def main():
    import argparse,hashlib,shutil
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--report',type=Path)
    a=ap.parse_args()
    assert a.input.resolve()!=a.output.resolve(), 'input and output must be distinct in pipeline mode'
    a.output.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(a.input,a.output)
    before=hashlib.sha256(a.output.read_bytes()).hexdigest()
    patch(a.output)
    after=hashlib.sha256(a.output.read_bytes()).hexdigest()
    with ZipFile(a.output) as z:
        root=ET.fromstring(z.read(DOC))
    ps={p.get(W14+'paraId'):p for p in root.iter(W+'p') if p.get(W14+'paraId')}
    assert START in ps and ANCHOR in ps,(START,ANCHOR)
    title=plain(ps[START]).strip()
    assert title=='قبلي ٤ — انتظام الانتقال البرهاني',title
    body=[p.get(W14+'paraId') for p in root.find(W+'body').iter(W+'p') if p.get(W14+'paraId')]
    assert body.index(START)<body.index(ANCHOR),(body.index(START),body.index(ANCHOR))
    report={
        'status':'verified',
        'input':str(a.input),
        'output':str(a.output),
        'transition_start_para_id':START,
        'anchor_para_id':ANCHOR,
        'transition_title':title,
        'transition_precedes_anchor':True,
        'input_sha256':before,
        'output_sha256':after,
    }
    if a.report:
        a.report.parent.mkdir(parents=True,exist_ok=True)
        a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,ensure_ascii=False))

if __name__=='__main__':
    main()
