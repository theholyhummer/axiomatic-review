"""Insert author-requested chapter-zero section headings and explanatory preludes.

The JSON is editorial only. Existing paragraphs, formulas and tables are not edited.
The detailed TOC is rebuilt by rebuild_reference_book_layout after insertion.
"""
from pathlib import Path
from lxml import etree as E
import json

W = '{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14 = '{http://schemas.microsoft.com/office/word/2010/wordml}'
PLAN = Path(__file__).resolve().parents[1] / 'review/chapter-zero-sections.json'
PREFIX = '6C0E'
CAPTION = 'ChapterZeroSectionsOverview'

def plan():
    return json.loads(PLAN.read_text(encoding='utf-8'))

def text(p):
    return ''.join(t.text or '' for t in p.iter(W+'t')).strip()

def el(parent, name, **attrs):
    p = E.SubElement(parent, W+name)
    for k,v in attrs.items():
        p.set(W+k, str(v))
    return p

def pid(n):
    return PREFIX+f'{n:04X}'

def para(s, n, style='Normal', bold=False, heading=False):
    p=E.Element(W+'p',{W14+'paraId':pid(n),W14+'textId':'77777777'})
    pr=el(p,'pPr')
    el(pr,'pStyle',val=style)
    if heading: el(pr,'keepNext',val=1)
    el(pr,'bidi',val=1)
    el(pr,'spacing',before=80 if not heading else 180,after=80,line=280,lineRule='auto')
    el(pr,'jc',val='center')
    r=el(p,'r');rp=el(r,'rPr')
    font='A Jannat LT' if heading else 'Lotus Light'
    el(rp,'rFonts',ascii=font,hAnsi=font,cs=font,eastAsia=font)
    el(rp,'b',val=int(bold));el(rp,'bCs',val=int(bold))
    el(rp,'sz',val=35 if style=='Heading2' else 28);el(rp,'szCs',val=35 if style=='Heading2' else 28)
    el(rp,'rtl',val=1);el(rp,'lang',val='ar-SA',bidi='ar-SA')
    el(r,'t').text=s
    return p

def overview(data):
    t=E.Element(W+'tbl')
    pr=el(t,'tblPr');el(pr,'bidiVisual',val=1);el(pr,'tblW',w=9600,type='dxa');el(pr,'jc',val='center')
    b=el(pr,'tblBorders')
    for tag in ('top','left','bottom','right','insideH','insideV'):
        if tag in ('left','right','insideV'):el(b,tag,val='nil')
        else:el(b,tag,val='single',sz=4,color='000000',space=0)
    el(pr,'tblLayout',type='fixed')
    m=el(pr,'tblCellMar')
    for tag in ('top','left','bottom','right'):el(m,tag,w=90,type='dxa')
    el(pr,'tblCaption',val=CAPTION)
    widths=(4600,1400,3600)
    grid=el(t,'tblGrid')
    for width in widths:el(grid,'gridCol',w=width)
    rows=[('القسم','القبليات','موضوع البحث')]
    for s in data['sections']:
        rows.append((s['title'],f"{s['start']}–{s['end']}",s['subject']))
    for i,row in enumerate(rows):
        tr=el(t,'tr');trp=el(tr,'trPr');el(trp,'cantSplit')
        if i==0:el(trp,'tblHeader')
        for j,(label,width) in enumerate(zip(row,widths)):
            tc=el(tr,'tc');tcp=el(tc,'tcPr');el(tcp,'tcW',w=width,type='dxa');el(tcp,'vAlign',val='center')
            tc.append(para(label,0x100+i*3+j,bold=(i==0)))
    return t

def anchor(body,value):
    ps=[p for p in body.iter(W+'p') if p.get(W14+'paraId')==value]
    if len(ps)!=1:raise AssertionError(('missing or duplicate section anchor',value,len(ps)))
    p=ps[0]
    while p.getparent() is not body:p=p.getparent()
    return p

def original_signature(body, exclude):
    return [(p.get(W14+'paraId'),text(p)) for p in body.iter(W+'p') if p.get(W14+'paraId') and p.get(W14+'paraId') not in exclude]

def generated_ids(data):
    ids={pid(1)}|{pid(i+2) for i in range(len(data['intro']))}
    ids|={pid(0x100+i*3+j) for i in range(len(data['sections'])+1) for j in range(3)}
    for i,s in enumerate(data['sections']):
        base=0x200+i*0x20
        ids|={pid(base+j) for j in range(2+len(s['paragraphs']))}
    return ids

def own_table(t):
    c=t.find(W+'tblPr/'+W+'tblCaption')
    return c is not None and c.get(W+'val')==CAPTION

def apply(body):
    data=plan();ids=generated_ids(data)
    # The three ranges partition the canonical preliminary sequence in reading order.
    assert [n for s in data['sections'] for n in range(s['start'],s['end']+1)]==list(range(7))
    # Remove only our own nodes on repeated generation. An old detailed TOC is rebuilt by the caller.
    for t in list(body.findall(W+'tbl')):
        if own_table(t):body.remove(t)
    for p in list(body.findall(W+'p')):
        if p.get(W14+'paraId') in ids:body.remove(p)
    existing={p.get(W14+'paraId') for p in body.iter(W+'p')}
    assert not existing.intersection(ids), existing.intersection(ids)
    original=original_signature(body,ids)
    math_before=[E.tostring(x) for x in body.iter('{http://schemas.openxmlformats.org/officeDocument/2006/math}oMath')]
    # The original chapter subtitle may have been normalized by an earlier layer.
    locs=[p for p in body.iter(W+'p') if p.get(W14+'paraId')==data['chapter_anchor']]
    if locs:
        pos=body.index(anchor(body,data['chapter_anchor']))+1
    else:
        pos=body.index(anchor(body,data['fallback_anchor']))
    body.insert(pos,overview(data));pos+=1
    body.insert(pos,para('تمهيد',1,'Heading3',True,True));pos+=1
    for j,s in enumerate(data['intro']):
        body.insert(pos,para(s,j+2));pos+=1
    for i,s in enumerate(data['sections']):
        p=anchor(body,s['anchor']);base=0x200+i*0x20
        nodes=[para(s['title'],base,'Heading2',True,True),para('تمهيد',base+1,'Heading3',True,True)]
        nodes += [para(t,base+2+j) for j,t in enumerate(s['paragraphs'])]
        for node in nodes:p.addprevious(node)
    assert original_signature(body,ids)==original,'existing paragraph identity, order or text changed'
    assert math_before==[E.tostring(x) for x in body.iter('{http://schemas.openxmlformats.org/officeDocument/2006/math}oMath')]
    return {'sections':len(data['sections']),'preliminaries':7,'intro_paragraphs':len(data['intro']),
            'section_prelude_paragraphs':sum(len(s['paragraphs']) for s in data['sections']),
            'heading2_ids':[pid(0x200+i*0x20) for i in range(len(data['sections']))],'source_anchors_preserved':True}

def verify(body, check_text=True):
    data=plan()
    ids=generated_ids(data)
    byid={p.get(W14+'paraId'):p for p in body.iter(W+'p') if p.get(W14+'paraId') in ids}
    assert len(byid)==len(ids),(len(byid),len(ids),sorted(ids-byid.keys()))
    assert sum(p.get(W14+'paraId') in ids for p in body.iter(W+'p'))==len(ids)
    ts=[t for t in body.findall(W+'tbl') if own_table(t)]
    assert len(ts)==1 and len(ts[0].findall(W+'tr'))==len(data['sections'])+1
    assert ts[0].find(W+'tblPr/'+W+'bidiVisual') is not None
    assert all(len(row.findall(W+'tc'))==3 for row in ts[0].findall(W+'tr'))
    for i,s in enumerate(data['sections']):
        base=0x200+i*0x20;p=byid[pid(base)]
        assert p.find(W+'pPr/'+W+'pStyle').get(W+'val')=='Heading2'
        assert text(p)==s['title']
        assert byid[pid(base+1)].find(W+'pPr/'+W+'pStyle').get(W+'val')=='Heading3'
        assert text(byid[pid(base+1)])=='تمهيد'
        assert body.index(p)<body.index(anchor(body,s['anchor']))
        if check_text:
            assert all(text(byid[pid(base+2+j)])==t for j,t in enumerate(s['paragraphs']))
        names=[b.get(W+'name') for b in p.iter(W+'bookmarkStart') if (b.get(W+'name') or '').startswith('DToc')]
        assert len(names)==1,(s['title'],names)
        target=names[0]
        links=[h for h in body.iter(W+'hyperlink') if h.get(W+'anchor')==target]
        assert len(links)==1 and text(links[0])==s['title']
        toc=links[0].getparent()
        assert toc.find(W+'pPr/'+W+'pStyle').get(W+'val')=='TOC2'
        assert any('PAGEREF '+target in (x.text or '') for x in toc.iter(W+'instrText'))
    if check_text:
        assert all(text(byid[pid(2+j)])==t for j,t in enumerate(data['intro']))
    return {'status':'verified','sections':3,'preliminaries':7,'native_overview_rows':4,'toc2_entries':3,'all_generated_paragraph_ids_unique':True}

if __name__=='__main__':
    from zipfile import ZipFile
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('docx',type=Path)
    ap.add_argument('--report',type=Path,required=True)
    ap.add_argument('--structure-only',action='store_true',
                    help='verify generated IDs styles order TOC and geometry after intentional prose cleanup without requiring pre-cleanup paragraph bytes')
    ns=ap.parse_args()
    with ZipFile(ns.docx) as z:
        body=E.fromstring(z.read('word/document.xml'),E.XMLParser(huge_tree=True)).find(W+'body')
        report=verify(body,check_text=not ns.structure_only)
    report['text_mode']='structure_only_after_prose_cleanup' if ns.structure_only else 'exact_generated_text'
    ns.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(report)
