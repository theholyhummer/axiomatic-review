"""Insert author-requested chapter-four section headings and explanatory preludes.

The JSON is editorial only. Existing paragraphs, formulas and tables are not edited.
The detailed TOC is rebuilt by rebuild_reference_book_layout after insertion.
"""
from pathlib import Path
from lxml import etree as E
import json

W = '{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14 = '{http://schemas.microsoft.com/office/word/2010/wordml}'
PLAN = Path(__file__).resolve().parents[1] / 'review/chapter-four-sections.json'
PREFIX = '6C4E'
CAPTION = 'ChapterFourSectionsOverview'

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
    rows=[('القسم','الوصول','موضوع البحث')]
    for s in data['sections']:
        rows.append((s['title'],f"{s['start']}–{s['end']}",s['subject']))
    for i,row in enumerate(rows):
        tr=el(t,'tr');trp=el(tr,'trPr');el(trp,'cantSplit')
        if i==0:el(trp,'tblHeader')
        for j,(label,width) in enumerate(zip(row,widths)):
            tc=el(tr,'tc');tcp=el(tc,'tcPr');el(tcp,'tcW',w=width,type='dxa');el(tcp,'vAlign',val='center')
            tc.append(para(label,0x100+i*3+j,bold=(i==0)))
    return t


CHAPTER='7E455330'
SUBTITLE='0983184C'
END='18BD28BE'

def style(p):
    q=p.find(W+'pPr/'+W+'pStyle')
    return q.get(W+'val') if q is not None else ''

def region(body):
    a=[i for i,x in enumerate(body) if x.get(W14+'paraId')==SUBTITLE]
    z=[i for i,x in enumerate(body) if x.get(W14+'paraId')==END]
    assert len(a)==len(z)==1 and a[0]<z[0],(a,z)
    return list(body)[a[0]+1:z[0]]

def section_head(body,s):
    ps=[p for x in region(body) for p in x.iter(W+'p') if text(p)==s['title'] and style(p) in ('Heading2','Heading3')]
    assert len(ps)==1,(s['title'],len(ps))
    return ps[0]

def own_table(t):
    q=t.find(W+'tblPr/'+W+'tblCaption')
    return q is not None and q.get(W+'val')==CAPTION

def generated_ids(data):
    ids={pid(0x100+i*3+j) for i in range(len(data['sections'])+1) for j in range(3)}
    for i,s in enumerate(data['sections']):
        ids|={pid(0x200+i*0x20+j) for j in range(1+len(s['paragraphs']))}
    return ids

def apply(body):
    data=plan()
    assert [n for s in data['sections'] for n in range(s['start'],s['end']+1)]==list(range(47,56))
    ids=generated_ids(data)
    for x in list(body):
        if x.tag==W+'tbl' and own_table(x) or x.tag==W+'p' and x.get(W14+'paraId') in ids:
            body.remove(x)
    assert not ids.intersection(p.get(W14+'paraId') for p in body.iter(W+'p'))
    original=[(p.get(W14+'paraId'),text(p)) for p in body.iter(W+'p')]
    math=[E.tostring(x) for x in body.iter('{http://schemas.openxmlformats.org/officeDocument/2006/math}oMath')]
    subtitle=next(x for x in body if x.get(W14+'paraId')==SUBTITLE)
    body.insert(body.index(subtitle)+1,overview(data))
    for i,s in enumerate(data['sections']):
        h=section_head(body,s)
        assert h.getparent() is body
        h.find(W+'pPr/'+W+'pStyle').set(W+'val','Heading2')
        base=0x200+i*0x20
        nodes=[para('تمهيد',base,'Heading3',True,True)]
        nodes.extend(para(t,base+1+j) for j,t in enumerate(s['paragraphs']))
        for x in reversed(nodes): h.addnext(x)
    assert original==[(p.get(W14+'paraId'),text(p)) for p in body.iter(W+'p') if p.get(W14+'paraId') not in ids]
    assert math==[E.tostring(x) for x in body.iter('{http://schemas.openxmlformats.org/officeDocument/2006/math}oMath')]
    return verify(body,False)

def verify(body,toc=False):
    data=plan();ids=generated_ids(data)
    ps=[p for p in body.iter(W+'p') if p.get(W14+'paraId') in ids]
    byid={p.get(W14+'paraId'):p for p in ps}
    assert len(ps)==len(byid)==len(ids),(len(ps),len(byid),len(ids))
    ts=[x for x in region(body) if x.tag==W+'tbl' and own_table(x)]
    assert len(ts)==1 and len(ts[0].findall(W+'tr'))==4
    assert ts[0].find(W+'tblPr/'+W+'bidiVisual') is not None
    intro=[x for x in region(body) if x.tag==W+'p' and text(x)=='تمهيد باب الاخلاق']
    assert len(intro)==1 and body.index(ts[0])<body.index(intro[0])
    for i,s in enumerate(data['sections']):
        h=section_head(body,s);base=0x200+i*0x20
        assert style(h)=='Heading2'
        assert text(byid[pid(base)])=='تمهيد' and style(byid[pid(base)])=='Heading3'
        for j,t in enumerate(s['paragraphs']):
            assert text(byid[pid(base+1+j)])==t,(s['title'],j)
            assert style(byid[pid(base+1+j)])=='Normal'
        positions={p.get(W14+'paraId'):j for j,p in enumerate(body.iter(W+'p')) if p.get(W14+'paraId')}
        units=[p for x in region(body) for p in x.iter(W+'p') if style(p)=='Heading3' and text(p).replace('٤','4').replace('٥','5').replace('٧','7').replace('٨','8').replace('٩','9').replace('٠','0').replace('١','1').replace('٢','2').replace('٣','3').replace('٦','6')=='الوصل '+str(s['start'])]
        assert len(units)==1,(s['start'],len(units))
        assert positions[h.get(W14+'paraId')]<positions[pid(base)]<positions[pid(base+len(s['paragraphs']))]<positions[units[0].get(W14+'paraId')]
        if toc:
            names=[b.get(W+'name') for b in h.iter(W+'bookmarkStart') if (b.get(W+'name') or '').startswith('DToc')]
            assert len(names)==1,(s['title'],names)
            links=[l for l in body.iter(W+'hyperlink') if l.get(W+'anchor')==names[0]]
            assert len(links)==1 and text(links[0])==s['title'] and style(links[0].getparent())=='TOC2'
            assert any('PAGEREF '+names[0] in (q.text or '') for q in links[0].getparent().iter(W+'instrText'))
    return {'status':'verified','sections':3,'connections':9,'native_overview_rows':4,'toc2_entries':3 if toc else None,'section_prelude_paragraphs':sum(len(s['paragraphs']) for s in data['sections'])}

if __name__=='__main__':
    from zipfile import ZipFile
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('docx',type=Path);ap.add_argument('--report',type=Path,required=True)
    ns=ap.parse_args()
    with ZipFile(ns.docx) as z:
        body=E.fromstring(z.read('word/document.xml'),E.XMLParser(huge_tree=True)).find(W+'body')
        report=verify(body,True)
    ns.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(report)
