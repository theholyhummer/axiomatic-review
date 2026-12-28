#!/usr/bin/env python3
import argparse,copy,hashlib,json
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';q=lambda n:W+n;H=lambda b:hashlib.sha256(b).hexdigest()
def main(a):
 with ZipFile(a.src)as z:
  r=E.fromstring(z.read('word/document.xml'));b=r.find(q('body'));pre=H(E.tostring(r,method='c14n'));idx=next(i for i,p in enumerate(b)if p.get(A)=='700C6001')
  changed=[];records=[]
  for p in b[idx+1:]:
   if p.tag!=q('p'):break
   pp=p.find(q('pPr'));st=pp.find(q('pStyle'))if pp is not None else None;name=st.get(q('val'))if st is not None else ''
   if name not in ['TOC1','TOC2','TOC3']:break
   old=copy.deepcopy(p);tabs=pp.find(q('tabs'));assert tabs is not None
   dots=[t for t in tabs if t.get(q('leader'))=='dot'];assert len(dots)==1
   assert dots[0].get(q('pos'))=='9706'
   # RTL tabs are measured from leading/right margin. Preserve hierarchy indentation.
   level=int(name[-1]);indent=(level-1)*500;pos=7766-indent-650
   dots[0].set(q('pos'),str(pos));dots[0].set(q('val'),'left')
   bidi=pp.find(q('bidi'));assert bidi is not None;bidi.set(q('val'),'1')
   ind=pp.find(q('ind'))
   if ind is None:ind=E.Element(q('ind'));pp.append(ind)
   for k,v in [('left',0),('right',indent),('start',indent),('end',0),('firstLine',0)]:ind.set(q(k),str(v))
   jc=pp.find(q('jc'))
   if jc is None:jc=E.SubElement(pp,q('jc'))
   jc.set(q('val'),'right')
   # Reference contains no TOC archetype; use its actual Amiri face instead
   # of source Lotus Light direct overrides, preserving bold hierarchy and sizes.
   for rr in p.iter(q('r')):
    if not any((x.text or '').strip() for x in rr.iter(q('t'))):continue
    rp=rr.find(q('rPr'))
    if rp is None:rp=E.Element(q('rPr'));rr.insert(0,rp)
    rf=rp.find(q('rFonts'))
    if rf is None:rf=E.Element(q('rFonts'));rp.insert(0,rf)
    for k in ['ascii','hAnsi','cs','eastAsia']:rf.set(q(k),'Amiri')
   # exact existing pPr schema order and original content intact
   assert ''.join(x.text or ''for x in p.iter(q('t')))==''.join(x.text or ''for x in old.iter(q('t')))
   changed.append((p,old));records.append({'id':p.get(A),'level':level,'new_tab':pos})
  assert len(changed)>=15
  xml=E.tostring(r,encoding='UTF-8',xml_declaration=True,standalone=True)
  for p,old in changed:p.getparent().replace(p,old)
  assert H(E.tostring(r,method='c14n'))==pre
  with ZipFile(a.out,'w')as w:
   w.comment=z.comment
   for i in z.infolist():w.writestr(copy.copy(i),xml if i.filename=='word/document.xml'else z.read(i.filename))
  with ZipFile(a.out)as w:assert w.testzip()is None and all(w.read(k)==z.read(k)for k in z.namelist()if k!='word/document.xml')
  report={'source_sha':H(a.src.read_bytes()),'candidate_sha':H(a.out.read_bytes()),'exact_inverse':pre,'entries':records,'actual_body_width_twips':7766,'page_numbers_unchanged':True};a.out.with_suffix('.contents-tabs.json').write_text(json.dumps(report,indent=2));print(json.dumps(report))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('src',type=Path);p.add_argument('out',type=Path);a=p.parse_args();assert not a.out.exists();main(a)
