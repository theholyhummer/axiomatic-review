#!/usr/bin/env python3
"""Authoritative insertion and verification of the fourteenth obligation (canonical 13).

The original corpus and preceding thirteen obligations remain immutable. Only
new stable paragraph identities are generated.  The five local temporary
assumptions receive the same native ObligationFitch carrier as preceding
obligations, without a fictitious root rail.  The remaining steps are ordinary
centered RTL proof paragraphs.  Repeated regeneration replaces only this unit.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
import tempfile
from copy import copy, deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

import continuous_fitch as f

ROOT=Path(__file__).resolve().parents[1]
MANIFEST=ROOT/'review/obligation-thirteen.json'
VERIFICATION=ROOT/'review/obligation-thirteen-verification.json'
DOC='word/document.xml'
W,P=f.W,f.P
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
XML='{http://www.w3.org/XML/1998/namespace}'
CAP='ObligationFitch'
NS={'w':W[1:-1]}

def cfg():
    data=json.loads(MANIFEST.read_text(encoding='utf-8'))
    assert data['canonical_label']==13 and data['ordinal']==14
    rows=data['rows']
    assert len({r['pid'] for r in rows})==len(rows)
    assert [r['n'] for r in rows if r['kind']=='step']==list(range(1,42))
    assert all(r['theorem'] for r in rows if r['kind'] in {'material','definition','step','objection','note'})
    assert len([r for r in rows if r['kind']=='objection'])==10
    return data

def text(p):
    return ''.join(x.text or '' for x in p.iter(W+'t')).strip()

def snapshot(root,excluded):
    return [(p.get(P),text(p)) for p in root.iter(W+'p')
            if p.get(P) and p.get(P) not in excluded]

def top(body,p):
    while p.getparent() is not body:
        p=p.getparent()
        if p is None:
            raise AssertionError('anchor outside body')
    return p

def style(p):
    v=p.find(W+'pPr/'+W+'pStyle')
    return v.get(W+'val') if v is not None else 'Normal'

def first_rpr(p):
    rp=next((r.find(W+'rPr') for r in p.iter(W+'r')
             if r.find(W+'t') is not None and r.find(W+'rPr') is not None),None)
    return deepcopy(rp) if rp is not None else E.Element(W+'rPr')

def regular_rprops(rp, bold=False):
    for k in ('rStyle','b','bCs','rtl','vertAlign','vanish','specVanish'):
        for n in rp.findall(W+k):rp.remove(n)
    # The final package's schema-order repair will also order these properties.
    E.SubElement(rp,W+'b').set(W+'val','1' if bold else '0')
    E.SubElement(rp,W+'bCs').set(W+'val','1' if bold else '0')
    E.SubElement(rp,W+'rtl').set(W+'val','1')

def new_paragraph(row,template):
    heading=row['kind'] in ('heading','title')
    p=E.Element(W+'p',{P:row['pid']})
    pr=template.find(W+'pPr')
    pr=deepcopy(pr) if pr is not None else E.Element(W+'pPr')
    for k in ('sectPr','numPr','pBdr','framePr','pPrChange','outlineLvl'):
        for x in pr.findall(W+k):pr.remove(x)
    f.prop(pr,'pStyle',val='Heading3' if heading else 'Normal')
    f.prop(pr,'bidi',val=1)
    f.prop(pr,'jc',val='center')
    f.prop(pr,'ind',left=0,right=0,firstLine=0)
    f.prop(pr,'keepNext',val=1 if heading or row['kind']=='material_title' else 0)
    f.prop(pr,'pageBreakBefore',val=0)
    f.prop(pr,'keepLines',val=0)
    # Preserve source typography; explicitly override inherited weight on
    # the paragraph mark as well as every visible run. The source internal
    # heading template can carry a bold marker even with regular text.
    mark=pr.find(W+'rPr')
    if mark is not None:
        regular_rprops(mark,heading)
    p.append(pr)
    r=E.SubElement(p,W+'r')
    rp=first_rpr(template);regular_rprops(rp,heading)
    r.append(rp)
    t=E.SubElement(r,W+'t');t.set(XML+'space','preserve');t.text=row['text']
    f.order(pr,f.PO)
    return p

def apply(root,data):
    body=root.find(W+'body')
    rows=data['rows'];ids={r['pid'] for r in rows}
    original=snapshot(root,ids)
    math=[E.tostring(x) for x in root.iter(f.M+'oMath')]
    sections=[E.tostring(x) for x in root.iter(W+'sectPr')]
    # Remove only previously generated unit containers.  A mixed container
    # is an error: no neighboring paragraph can be accidentally discarded.
    for node in list(body):
        pids={p.get(P) for p in node.iter(W+'p') if p.get(P)}
        if pids & ids:
            assert pids<=ids,('mixed generated and historical paragraphs',sorted(pids-ids))
            body.remove(node)
    seen={p.get(P):p for p in body.iter(W+'p') if p.get(P)}
    assert not (ids & set(seen)),('duplicate generated anchors',ids&set(seen))
    old=top(body,seen[data['anchor_after']])
    blank=top(body,seen[data['anchor_blank']])
    nxt=top(body,seen[data['anchor_next']])
    assert body.index(old)<body.index(blank)<body.index(nxt)
    templates={
      'heading':seen[data['prior_heading']],
      'title':seen[data['prior_title']],
      'material_title':seen[data['prior_internal_heading']],
      'body':seen[data['prior_body']],
    }
    at=body.index(old)+1
    paragraphs={}
    for r in rows:
        p=new_paragraph(r,templates.get(r['kind'],templates['body']))
        body.insert(at,p);at+=1
        paragraphs[r['pid']]=p
    # Scope maps are explicit from the manuscript: no inferred/temporary root
    # assumption and no crossing intervals. Discharge rows remain in the root.
    numbered={r['n']:r for r in rows if r['kind']=='step'}
    seen_steps=set()
    sec=body.find(W+'sectPr')
    pg=sec.find(W+'pgSz');mar=sec.find(W+'pgMar')
    width=int(pg.get(W+'w'))-int(mar.get(W+'left'))-int(mar.get(W+'right'))
    for scope,nums in data['scopes'].items():
        assert nums==list(range(nums[0],nums[-1]+1))
        assert not (seen_steps&set(nums))
        seen_steps.update(nums)
        group=[paragraphs[numbered[n]['pid']] for n in nums]
        assert all(numbered[n]['scope']==scope for n in nums)
        depth={p.get(P):1 for p in group};opening={group[0].get(P)}
        grid=f.make_grid(body,group,depth,opening,width)
        grid.find(W+'tblPr/'+W+'tblCaption').set(W+'val',CAP)
        first=grid.findall(W+'tr')[0].findall(W+'tc')
        f.cell_format(first[0],{'right','bottom'})
    assert snapshot(root,ids)==original,'existing paragraph text or order changed'
    assert [E.tostring(x) for x in root.iter(f.M+'oMath')]==math,'native math changed'
    assert [E.tostring(x) for x in root.iter(W+'sectPr')]==sections,'section properties changed'

def apply_docx(path):
    data=cfg();path=Path(path)
    fd,tmp=tempfile.mkstemp(suffix='.docx',dir=path.parent);os.close(fd)
    try:
        with ZipFile(path) as z:
            root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
            apply(root,data)
            with ZipFile(tmp,'w') as out:
                out.comment=z.comment
                for item in z.infolist():
                    content=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True) if item.filename==DOC else z.read(item.filename)
                    out.writestr(copy(item),content)
            with ZipFile(tmp) as check:
                assert check.testzip() is None and z.namelist()==check.namelist()
                assert all(check.read(n)==z.read(n) for n in z.namelist() if n!=DOC)
        os.replace(tmp,path)
    finally:
        if os.path.exists(tmp):os.unlink(tmp)
    return {'label':data['canonical_label'],'ordinal':data['ordinal'],
            'paragraphs':len(data['rows']),'scopes':len(data['scopes'])}

def verify(path,require=True,write_report=True, require_toc=True):
    data=cfg();rows=data['rows'];ids={r['pid'] for r in rows}
    with ZipFile(path) as z:
        assert z.testzip() is None
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
    body=root.find(W+'body')
    ordered=[p for p in body.iter(W+'p') if p.get(P)]
    by={p.get(P):p for p in ordered}
    present=ids & set(by)
    if not present and not require:return None
    assert present==ids,('missing added obligation paragraphs',ids-present)
    assert len([p for p in ordered if p.get(P) in ids])==len(ids)
    assert [p.get(P) for p in ordered if p.get(P) in ids]==[r['pid'] for r in rows]
    first=ordered.index(by[rows[0]['pid']]);last=ordered.index(by[rows[-1]['pid']])
    assert ordered.index(by[data['anchor_after']])<first<last<ordered.index(by[data['anchor_blank']])<ordered.index(by[data['anchor_next']])
    assert [p.get(P) for p in ordered[first:last+1]]==[r['pid'] for r in rows]
    for r in rows:
        p=by[r['pid']]
        assert text(p)==r['text'],(r['pid'],'generated prose changed',text(p),r['text'])
        assert style(p)==('Heading3' if r['kind'] in {'heading','title'} else 'Normal'),(r['pid'],style(p))
        assert p.find(W+'pPr/'+W+'bidi') is not None
        assert p.find(W+'pPr/'+W+'jc').get(W+'val')=='center',(r['pid'],'not centered')
        if r['kind'] not in {'heading','title'}:
            for prop in ('b','bCs'):
                for flag in p.iter(W+prop):
                    assert flag.get(W+'val') in {'0','false','off'},(r['pid'],prop)
    numbered={r['n']:r for r in rows if r['kind']=='step'}
    expected_scopes={numbered[nums[0]]['pid']:[numbered[n]['pid'] for n in nums] for nums in data['scopes'].values()}
    got_scopes={}
    for tbl in root.iter(W+'tbl'):
        pids=[p.get(P) for p in tbl.iter(W+'p') if p.get(P)]
        if not (set(pids)&ids):continue
        assert f.cap(tbl)==CAP,(pids[0],f.cap(tbl))
        assert set(pids)<=ids
        assert pids[0] in expected_scopes
        assert pids==expected_scopes[pids[0]]
        got_scopes[pids[0]]=pids
        trs=tbl.findall(W+'tr');assert len(trs)==len(pids)
        for i,tr in enumerate(trs):
            cells=tr.findall(W+'tc')
            assert len(cells)==2,(pids[i],'unexpected rail count')
            assert any(p.get(P)==pids[i] for p in cells[-1].iter(W+'p'))
            edges={E.QName(x).localname for x in cells[0].find(W+'tcPr/'+W+'tcBorders') if x.get(W+'val')=='single'}
            assert 'right' in edges and ('bottom' in edges)==(i==0),(pids[i],edges)
    assert got_scopes==expected_scopes
    scoped_ids={pid for scope in expected_scopes.values() for pid in scope}
    for row in numbered.values():
        if row['pid'] not in scoped_ids:
            pg=by[row['pid']]
            assert pg.getparent() is body, (row['pid'],'artificial carrier')
            assert pg.find(W+'pPr/'+W+'pBdr') is None, (row['pid'],'artificial root rail')
    # The old and new labels are native Heading3 headings, and the new
    # detailed-TOC entry must target the newly generated heading itself.
    if require_toc:
        heading=by[rows[0]['pid']]
        bms={b.get(W+'name') for b in heading.iter(W+'bookmarkStart')}
        assert 'DTocObligation13' in bms,bms
        links=[x for x in root.iter(W+'hyperlink') if x.get(W+'anchor')=='DTocObligation13']
        assert len(links)==1 and text(links[0]).startswith('إلزام ١٣'),('detailed TOC',len(links))
    scope=(ROOT/'formal/scope.tsv').read_text(encoding='utf-8')
    for r in rows:
        if r['theorem']:
            name='WaslFasl.ObligationThirteen.'+r['theorem']
            assert any(line.startswith(name+'\t') and r['pid'] in line.split('\t')[1].split()
                       for line in scope.splitlines()),(r['pid'],name)
    result={'status':'verified','canonical_label':13,'ordinal':14,
            'paragraphs':len(rows),'numbered_steps':41,
            'objections':10,'local_assumption_scopes':len(got_scopes),
            'root_rails':0,'historical_boundary_preserved':True,
            'scope_rows_verified':sum(bool(r['theorem']) for r in rows),
            'native_detailed_toc_verified':require_toc,
            'word_sha256':hashlib.sha256(Path(path).read_bytes()).hexdigest()}
    if write_report:
        VERIFICATION.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print('Obligation 13:',json.dumps(result,ensure_ascii=False))
    return result

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('docx',type=Path)
    ap.add_argument('--verify',action='store_true')
    a=ap.parse_args()
    if a.verify:verify(a.docx)
    else:print(apply_docx(a.docx))
