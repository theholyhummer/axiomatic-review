#!/usr/bin/env python3
"""Rebuild the exact E7 37-step native Fitch table from independently supplied
semantic scopes. Raw source text/paraIDs/step order unchanged. Max two logical
rails; each independent one-row hypothesis has a capped local rail with small
blank separation; only steps20–23 share parent rail. /9 analogy and held
/31–37 stay outside persistent scope. Source/candidate bytes outside table exact."""
import argparse,copy,hashlib,json
from pathlib import Path
from zipfile import ZipFile
from xml.parsers import expat
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';q=lambda n:W+n;H=lambda b:hashlib.sha256(b).hexdigest()
IDS='4F2160B7 4E882139 576F7241 697F0CB0 4A16BD6A 656D608D 301DE148 05585BC1 29C4B15D 79D503BD 7BFD6A62 43E73434 17CA7972 4DA1D9FD 55349500 5D4515E3 3E658D17 58E28D36 06503300 4DC14D6F 0BC46B47 09542F01 7D9BF348 62D0FAA7 062CCF49 0018C53E 515384F5 0C209602 59277429 59A033E4 71F39A5A 29755772 15A887DC 7D70B56C 67ECDA68 0483B076 26691BB5'.split()
LOCAL=set(range(1,6))|{7,8,10,11}|set(range(13,19))|set(range(25,31))
PARENT={20,21,22,23};CASES={21,22,23}
def txt(e):return ''.join(x.text or ''for x in e.iter(q('t')))
def ids(e):return [x.get(A)for x in e.iter(q('p'))if x.get(A)]
def cn(e):return H(E.tostring(e,method='c14n',exclusive=True))
def findraw(raw):
 p=expat.ParserCreate();depth=0;body=None;openend=None;start=None;found=False;hits=[]
 def enter(n,a):
  nonlocal depth,body,openend,start,found
  off=p.CurrentByteIndex
  if n=='w:body' and body is None:body=depth;openend=raw.index(b'>',off)+1
  elif body is not None:
   if depth==body+1:start=off;found=False
   if n=='w:p' and a.get('w14:paraId')=='4F2160B7':found=True
  depth+=1
 def exit(n):
  nonlocal depth,body,start,found
  depth-=1;off=p.CurrentByteIndex;end=raw.index(b'>',off)+1 if raw[off:off+2]==b'</'else off
  if body is not None and depth==body+1:
   if found:
    assert n=='w:tbl';hits.append((start,end))
   start=None;found=False
  if body is not None and depth==body and n=='w:body':body=None
 p.StartElementHandler=enter;p.EndElementHandler=exit;p.Parse(raw,True);assert len(hits)==1
 return openend,*hits[0]
def put(pr,k,at):
 e=pr.find(q(k))
 if e is None:e=E.SubElement(pr,q(k))
 e.attrib.clear()
 for n,v in at.items():e.set(q(n),str(v))
 return e
def tc_geometry(tc,w,span,edges):
 p=tc.find(q('tcPr'));assert p is not None;cw=p.find(q('tcW'));assert cw is not None;cw.set(q('w'),str(w));cw.set(q('type'),'dxa')
 g=p.find(q('gridSpan'))
 if span==1:
  if g is not None:p.remove(g)
 elif g is None:
  g=E.Element(q('gridSpan'));g.set(q('val'),str(span));p.insert(p.index(cw)+1,g)
 else:g.set(q('val'),str(span))
 b=p.find(q('tcBorders'));assert b is not None
 for e in b:
  name=E.QName(e).localname;e.attrib.clear()
  if name in edges:
   for k,v in [('val','single'),('sz','5'),('color','000000')]:e.set(q(k),v)
  else:e.set(q('val'),'nil')
 for side in edges:
  if b.find(q(side))is None:E.SubElement(b,q(side),{q('val'):'single',q('sz'):'5',q('color'):'000000'})
 assert set(E.QName(e).localname for e in b if e.get(q('val'))not in ('nil','none'))==set(edges)
 return tc
def spacer_row(rail_template,text_template,parent=False):
 tr=E.Element(q('tr'));pr=E.SubElement(tr,q('trPr'));E.SubElement(pr,q('trHeight'),{q('val'):'40',q('hRule'):'exact'})
 if parent:
  rr=copy.deepcopy(rail_template);tc_geometry(rr,240,1,{'right'});tr.append(rr)
 tc=copy.deepcopy(text_template)
 for ch in list(tc):
  if ch.tag!=q('tcPr'):tc.remove(ch)
 p=E.SubElement(tc,q('p'));pp=E.SubElement(p,q('pPr'));E.SubElement(pp,q('spacing'),{q('before'):'0',q('after'):'0',q('line'):'20',q('lineRule'):'exact'})
 tc_geometry(tc,10226 if parent else 10466,2 if parent else 3,set());tr.append(tc)
 assert not ids(tr) and not txt(tr).strip();return tr
def main(a):
 assert not a.out.exists() and H(a.src.read_bytes())==a.source_sha
 with ZipFile(a.src)as z:
  raw=z.read('word/document.xml');startbody,start,end=findraw(raw);oldraw=raw[start:end]
  wrapper=E.fromstring(raw[:startbody]+oldraw+b'</w:body></w:document>');t=wrapper.find(q('body'))[0]
  assert t.tag==q('tbl')and t.find(q('tblPr')+'/'+q('tblCaption')).get(q('val'))=='ObligationFitch'
  oldgrid=[int(e.get(q('w')))for e in t.find(q('tblGrid'))];assert oldgrid==[240]*21+[5426]
  rows=t.findall(q('tr'));assert len(rows)==37
  step_paras=[];step_hashes=[];row_records=[]
  for i,tr in enumerate(rows):
   cells=tr.findall(q('tc'));last=cells[-1];assert ids(last)==[IDS[i]] and all(not ids(c) and not txt(c).strip()for c in cells[:-1])
   pars=list(last.iter(q('p')));assert len(pars)==1 and pars[0].get(A)==IDS[i]
   step_paras.append(copy.deepcopy(pars[0]));step_hashes.append(cn(pars[0]))
  assert ids(t)==IDS
  rail_template=copy.deepcopy(rows[0].findall(q('tc'))[0]);text_template=copy.deepcopy(rows[0].findall(q('tc'))[-1])
  grid=t.find(q('tblGrid'))
  for e in list(grid):grid.remove(e)
  for v in [240,240,9986]:E.SubElement(grid,q('gridCol'),{q('w'):str(v)})
  old_rows=list(rows);separator_count=0
  for i,tr in enumerate(old_rows,1):
   cells=tr.findall(q('tc'));last=copy.deepcopy(cells[-1])
   for c in cells:tr.remove(c)
   scopes=2 if i in CASES else 1 if i in LOCAL or i==20 else 0
   for k in range(scopes):
    rr=copy.deepcopy(rail_template)
    # Parent rail only continuous over /20–23; local and inner case rail capped.
    tc_geometry(rr,240,1,{'right'});tr.append(rr)
   tc_geometry(last,10466-240*scopes,3-scopes,{'bottom'}if i in LOCAL or i in PARENT else set());tr.append(last)
   row_records.append({'step':i,'id':IDS[i-1],'logical_rail_count':scopes,'scope':'parent+case'if i in CASES else 'parent'if i==20 else 'capped_local'if i in LOCAL else 'unscoped','actual_text_sha':step_hashes[i-1]})
   # Thin empty separators split visually adjacent independent local rails. Keep
   # outer parent only between individual /21–23 case rails, no source text added.
   if i<37 and i in LOCAL and i+1 in LOCAL:
    spacer=spacer_row(rail_template,text_template,False);tr.addnext(spacer);separator_count+=1
   elif i in {21,22}:
    spacer=spacer_row(rail_template,text_template,True);tr.addnext(spacer);separator_count+=1
  assert ids(t)==IDS
  after_steps=[p for p in t.iter(q('p'))if p.get(A)in IDS];assert [cn(p)for p in after_steps]==step_hashes
  assert all(len(tr.findall(q('tc')))<=3 for tr in t.findall(q('tr')))
  newraw=E.tostring(t,encoding='UTF-8',xml_declaration=False)
  outxml=raw[:start]+newraw+raw[end:];assert outxml[:start]==raw[:start]and outxml[start+len(newraw):]==raw[end:]
  # Exact inverse reconstructs original document bytes; all other package entries exact.
  assert outxml[:start]+oldraw+outxml[start+len(newraw):]==raw
  with ZipFile(a.out,'w')as w:
   w.comment=z.comment
   for info in z.infolist():w.writestr(copy.copy(info),outxml if info.filename=='word/document.xml'else z.read(info.filename))
  with ZipFile(a.out)as w:assert w.testzip()is None and all(w.read(n)==z.read(n)for n in z.namelist()if n!='word/document.xml')
  stem=a.out.with_suffix('');stem.with_suffix('.old-table.xml').write_bytes(oldraw);stem.with_suffix('.new-table.xml').write_bytes(newraw)
  report={'source_sha':H(a.src.read_bytes()),'candidate_sha':H(a.out.read_bytes()),'source_document_sha':H(raw),'candidate_document_sha':H(outxml),'exact_raw_inverse':H(raw),'old_table_sha':H(oldraw),'new_table_sha':H(newraw),'old_table_byte_range':[start,end],'old_grid':oldgrid,'new_grid':[240,240,9986],'original_step_count':37,'new_separator_rows_nontext':separator_count,'all_37_step_paraIDs_and_exact_native_text_paragraphs_preserved':True,'other_package_parts_exact':True,'scope_map_authorized':'W20 agent: exact E7 semantic map confirmed, /9 analogy unscoped; /31–37 held no persistent rail; only /20–23 parent rail','rows':row_records}
  a.out.with_suffix('.e7-rails-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));print(json.dumps({k:v for k,v in report.items()if k!='rows'}))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('src',type=Path);p.add_argument('source_sha');p.add_argument('out',type=Path);main(p.parse_args())
