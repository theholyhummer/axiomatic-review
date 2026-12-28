#!/usr/bin/env python3
"""Restore the required native 292pt figure cell width within 7 existing centered
three-cell diagram tables. Their side cells are empty spacers, not text. Keep each
original drawing, caption, cell and paraId; only reallocate the blank spacers."""
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import argparse,copy,hashlib,json
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';V='{urn:schemas-microsoft-com:vml}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';q=lambda x:W+x;H=lambda x:hashlib.sha256(x).hexdigest()
IDS={'7AF70041','7AF70042','7A77F0E2','7A77F0E1','7AF70043','7AF70044','7AF70045'}
def main(a):
 with ZipFile(a.src)as z:
  r=E.fromstring(z.read('word/document.xml'));pre=H(E.tostring(r,method='c14n'));found=set();patches=[];reports=[]
  for p in r.iter(q('p')):
   ident=p.get(A)
   if ident not in IDS:continue
   g=next(p.iter(V+'group'));assert 'width:292pt;'in g.get('style');tc=p.getparent();row=tc.getparent();t=row.getparent();assert tc.tag==q('tc')and row.tag==q('tr')and t.tag==q('tbl')
   cells=row.findall(q('tc'));assert len(cells)==3 and cells[1] is tc and len(t.findall(q('tr')))==1
   assert all(not ''.join(x.text or ''for x in c.iter(q('t'))).strip() and not any(True for _ in c.iter(q('drawing'))) and not any(True for _ in c.iter(q('pict'))) for c in [cells[0],cells[2]])
   grid=t.find(q('tblGrid')).findall(q('gridCol'));assert [int(x.get(q('w')))for x in grid]==[1404,4434,1404]
   old=copy.deepcopy(t);new=[681,5880,681]
   assert sum(new)==7242 and new[1]/20>292
   for x,w in zip(grid,new):x.set(q('w'),str(w))
   for c,w in zip(cells,new):cw=c.find(q('tcPr')+'/'+q('tcW'));assert cw.get(q('type'))=='dxa';cw.set(q('w'),str(w))
   found.add(ident);patches.append((t,old));reports.append({'id':ident,'shape':g.get('id'),'old_grid':[1404,4434,1404],'new_grid':new,'actual_figure_pt':292,'center_cell_pt':294,'caption_and_spacers_unchanged':True})
  assert found==IDS,(found,IDS-found)
  xml=E.tostring(r,encoding='UTF-8',xml_declaration=True,standalone=True)
  for t,o in patches:t.getparent().replace(t,o)
  assert H(E.tostring(r,method='c14n'))==pre
  with ZipFile(a.out,'w')as w:
   w.comment=z.comment
   for i in z.infolist():w.writestr(copy.copy(i),xml if i.filename=='word/document.xml'else z.read(i.filename))
  with ZipFile(a.out)as w:assert w.testzip()is None and all(w.read(k)==z.read(k)for k in z.namelist()if k!='word/document.xml')
  report={'source_sha':H(a.src.read_bytes()),'candidate_sha':H(a.out.read_bytes()),'exact_inverse':pre,'records':reports,'other_zip_parts_exact':True};a.out.with_suffix('.small-figures.json').write_text(json.dumps(report,indent=2));print(json.dumps(report))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('src',type=Path);p.add_argument('out',type=Path);a=p.parse_args();assert not a.out.exists();main(a)
