#!/usr/bin/env python3
"""Fit detailed native index leader tabs to actual A4 margin width. Formatting only:
206 exact existing entries, every PAGEREF/TC instruction, cached result and textual
Unicode preserved. No page-reference refresh. Supports diagnostic slice and full host."""
import argparse,copy,hashlib,json
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';q=lambda n:W+n;H=lambda b:hashlib.sha256(b).hexdigest()
def txt(p):return ''.join(x.text or ''for x in p.iter(q('t')))
def main(a):
 with ZipFile(a.src)as z:
  raw=z.read('word/document.xml');r=E.fromstring(raw);body=r.find(q('body'));pre=H(E.tostring(r,method='c14n'));blocks=list(body)
  i=next(k for k,p in enumerate(blocks)if p.get(A)=='494E5E36');assert any('الفهرس التفصيلي'in txt(b) for b in blocks[i:i+4])
  changed=[];records=[]
  for b in blocks[i:]:
   for p in b.iter(q('p')):
    pp=p.find(q('pPr'));tabs=pp.find(q('tabs'))if pp is not None else None
    if tabs is None:continue
    dots=[e for e in tabs if e.get(q('leader'))=='dot'and e.get(q('pos'))=='10306']
    if not dots:continue
    assert len(dots)==1
    old=copy.deepcopy(p);style=pp.find(q('pStyle'));name=style.get(q('val'))if style is not None else ''
    assert name in ['TOC1','TOC2','TOC3']
    ind=pp.find(q('ind'));indent=int(ind.get(q('right'),'0'))if ind is not None else 0
    assert indent in [0,780]
    # Reserve an actual left-side number gutter so long Arabic titles wrap
    # before the dot tab, never jumping to old default tabs beyond the margin.
    assert ind is not None
    for k,v in [('left',1200),('end',1200),('right',indent),('start',indent),('firstLine',0)]:ind.set(q(k),str(v))
    pos=7766-indent-650;dots[0].set(q('pos'),str(pos));dots[0].set(q('val'),'left')
    bidi=pp.find(q('bidi'))
    if bidi is None:bidi=E.Element(q('bidi'));pp.insert(pp.index(tabs)+1,bidi)
    bidi.set(q('val'),'1')
    jc=pp.find(q('jc'))
    if jc is None:jc=E.SubElement(pp,q('jc'))
    jc.set(q('val'),'right')
    # Reference has no detailed-index archetype; use Amiri like front contents.
    for rr in p.iter(q('r')):
     if not txt(rr).strip():continue
     rp=rr.find(q('rPr'))
     if rp is None:rp=E.Element(q('rPr'));rr.insert(0,rp)
     rf=rp.find(q('rFonts'))
     if rf is None:rf=E.Element(q('rFonts'));rp.insert(0,rf)
     for k in ['ascii','hAnsi','cs','eastAsia']:rf.set(q(k),'Amiri')
    # Exact actual field/cache/text preservation.
    def data(e):return [(x.tag,x.text,tuple(sorted(x.attrib.items())))for x in e.iter()if x.tag in [q('t'),q('instrText'),q('fldChar'),q('fldSimple'),q('tab'),q('br')]and not(x.tag==q('tab')and x.getparent().tag==q('tabs'))]
    assert data(p)==data(old)
    changed.append((p,old));records.append({'position':len(records)+1,'style':name,'new_tab_twips':pos,'cached_text':txt(p)})
  assert len(changed)==206,len(changed)
  xml=E.tostring(r,encoding='UTF-8',xml_declaration=True,standalone=True)
  for p,old in changed:p.getparent().replace(p,old)
  assert H(E.tostring(r,method='c14n'))==pre
  with ZipFile(a.out,'w')as w:
   w.comment=z.comment
   for info in z.infolist():w.writestr(copy.copy(info),xml if info.filename=='word/document.xml'else z.read(info.filename))
  with ZipFile(a.out)as w:assert w.testzip()is None and all(w.read(n)==z.read(n)for n in z.namelist()if n!='word/document.xml')
  rep={'source_sha':H(a.src.read_bytes()),'candidate_sha':H(a.out.read_bytes()),'exact_inverse':pre,'index_entries':records,'all_206_native_field_display_text_and_codes_exact':True,'global_pagination_not_refreshed':True,'other_zip_parts_exact':True};a.out.with_suffix('.detailed-index-tabs.json').write_text(json.dumps(rep,ensure_ascii=False,indent=2));print(json.dumps({k:v for k,v in rep.items()if k!='index_entries'}))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('src',type=Path);p.add_argument('out',type=Path);a=p.parse_args();assert not a.out.exists();main(a)
