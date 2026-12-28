#!/usr/bin/env python3
"""W14 isolated source-guarded native rebase. Preserves broad raw proof explanation."""
import argparse,copy,hashlib,json,re
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import continuous_fitch as cf
W=cf.W;A=cf.P;M=cf.M
SHA=lambda b:hashlib.sha256(b).hexdigest()
def at(x,k):
 m=list(re.finditer(rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>',x))
 assert len(m)==1,(k,len(m));return m[0].start()
def txt(p):return ''.join(t.text or '' for t in p.iter() if t.tag in (W+'t',M+'t'))
def ns(x):return next(E.iterparse(BytesIO(x),events=('start',)))[1].nsmap
def wrap(x,n):
 tmp=E.tostring(E.Element('fragment',nsmap=n));assert tmp.endswith(b'/>')
 return E.fromstring(tmp[:-2]+b'>'+x+b'</fragment>')
def sig(x):return [(p.get(A),txt(p))for p in x.iter(W+'p')if p.get(A)]
def geom(t):
 u=copy.deepcopy(t)
 for e in u.iter():
  if e.tag in {W+'t',M+'t'}:e.text='';e.attrib.pop('{http://www.w3.org/XML/1998/namespace}space',None)
 return SHA(E.tostring(u,method='c14n'))
def auth(x):
 return sorted((e.tag,tuple(sorted(e.attrib.items())),e.text or '')for e in x.iter()if e.tag in {W+'bookmarkStart',W+'bookmarkEnd',W+'fldChar',W+'instrText',W+'footnoteReference',W+'endnoteReference'})
def locked_sources(x,data):
 allowed={}
 for f,rows in data.items():
  for k,(h,t)in rows.items():assert SHA(t.encode())==h,(f,k);allowed.setdefault(k,set()).add(h)
 found={};width=None
 for _,p in E.iterparse(BytesIO(x),events=('end',),tag=(W+'p',W+'sectPr')):
  if p.tag==W+'p':
   k=p.get(A)
   if k in allowed:assert k not in found;found[k]=SHA(txt(p).encode())
  else:
   pg=p.find(W+'pgSz');mar=p.find(W+'pgMar')
   if pg is not None and mar is not None:width=int(pg.get(W+'w'))-int(mar.get(W+'left'))-int(mar.get(W+'right'))
  p.clear()
 assert found.keys()==allowed.keys()
 for k,h in found.items():assert h in allowed[k],('source changed',k,h)
 assert width is not None
 return found,width
def replace(p,t):
 slots=list(p.iter(W+'t'));assert slots and txt(p)
 assert not list(p.iter(M+'oMath')) and not list(p.iter(W+'footnoteReference'))
 i=next(i for i,s in enumerate(slots)if s.text)
 for j,s in enumerate(slots):
  s.text=t if j==i else ''
  if s.text and (s.text[0].isspace()or s.text[-1].isspace()):s.set('{http://www.w3.org/XML/1998/namespace}space','preserve')
 assert txt(p)==t
def clean_index(p):
 starts=[(e.get(W+'id'),e.get(W+'name'))for e in p.iter(W+'bookmarkStart')]
 assert starts==[('2477','FrontIndexTerms'),('2478','_Toc241424905')],starts
 fields=[e.get(W+'fldCharType')for e in p.iter(W+'fldChar')];assert fields==['begin','end']
 instr=[e.text for e in p.iter(W+'instrText')];assert len(instr)==1
 for tag in (W+'bookmarkStart',W+'bookmarkEnd',W+'fldChar',W+'instrText'):
  for e in list(p.iter(tag)):e.getparent().remove(e)
 return {'starts':starts,'field':instr[0]}
def new_para(template,aid,t,heading=False):
 p=copy.deepcopy(template);p.set(A,aid)
 p.set('{http://schemas.microsoft.com/office/word/2010/wordml}textId','77777777')
 for tag in (W+'bookmarkStart',W+'bookmarkEnd',W+'fldChar',W+'instrText',W+'footnoteReference',W+'endnoteReference'):
  for e in list(p.iter(tag)):e.getparent().remove(e)
 replace(p,t)
 pr=p.find(W+'pPr')
 if pr is None:pr=E.Element(W+'pPr');p.insert(0,pr)
 cf.prop(pr,'keepNext',val=1 if heading else 0)
 cf.prop(pr,'keepLines',val=1)
 cf.order(pr,cf.PO)
 return p
def main():
 ap=argparse.ArgumentParser()
 for k in ('source','prior','ledger','source-locks','output','report'):ap.add_argument('--'+k,type=Path,required=True)
 ap.add_argument('--source-sha',required=True);a=ap.parse_args()
 assert a.output not in (a.source,a.prior)
 L=json.loads(a.ledger.read_text());s=L['scope']
 assert SHA(a.source.read_bytes())==a.source_sha and SHA(a.prior.read_bytes())==s['prior_sha256']
 with ZipFile(a.source)as z,ZipFile(a.prior)as q:
  x=z.read('word/document.xml');y=q.read('word/document.xml')
  sources,width=locked_sources(x,json.loads(a.source_locks.read_text()))
  lo,hi=at(x,s['start']),at(x,s['end']);plo,phi=at(y,s['start']),at(y,s['end'])
  old=x[lo:hi];prior=y[plo:phi]
  assert SHA(old)==s['current_slice_sha256']and SHA(prior)==s['prior_slice_sha256']
  n=ns(x);yn=ns(y);base=wrap(old,n);pr=wrap(prior,yn)
  priorsig=sig(pr);old_sig=sig(base);assert len(priorsig)==156 and len(old_sig)==155
  bmap=dict(old_sig);ex=dict(priorsig);lockat=at(x,'79AB0E80');plockat=at(y,'79AB0E80');locked=x[lockat:hi]
  body=wrap(y[plo:plockat],yn)
  by={p.get(A):p for p in body.iter(W+'p')if p.get(A)};assert len(by)==147
  indexinfo=clean_index(by['499152EC'])
  for r in L['locks']:assert ex[r['anchor']]==r['prior']and bmap[r['anchor']]==r['expected'];ex[r['anchor']]=r['expected']
  for r in L['edits']:
   p=by[r['anchor']];assert txt(p)==r['before'],r['anchor']
   replace(p,r['after']);ex[r['anchor']]=r['after']
  for r in L['retained']:assert txt(by[r['anchor']])==r['text']
  # Only the first table is structurally replaced: old 1–9 outer reductio no longer applies.
  all_tables=list(body.iter(W+'tbl'));assert len(all_tables)==9
  t=next(t for t in body.findall(W+'tbl')if [p.get(A)for p in t.iter(W+'p')if p.get(A)]==L['old_main_rail_anchors'])
  preserved_geometry=[geom(x)for x in all_tables if x is not t]
  idx=body.index(t);ps=[p for p in t.iter(W+'p')if p.get(A)]
  for p in t.iter(W+'p'):
   if not p.get(A):assert not txt(p)
  for j,p in enumerate(ps):p.getparent().remove(p);body.insert(idx+j,p);cf.text_format(p)
  body.remove(t)
  heading_template=copy.deepcopy(by['04536244']);body_template=copy.deepcopy(by['4D4EC060'])
  for g in L['insertions']:
   after=by[g['after']];assert after.getparent() is body,(g['after'],'expected top-level')
   idx=body.index(after)+1
   for aid,content in g['rows']:
    assert aid not in ex
    heading=content in {'المسلمات:','التعريفات:','برهان التعريف','ملحق الاعتراضات على البرهان الكلي'}
    p=new_para(heading_template if heading else body_template,aid,content,heading)
    body.insert(idx,p);idx+=1;by[aid]=p;ex[aid]=content
  for aid in L['new_main_rail_anchors']:
   p=by[aid];assert p.getparent()is body;cf.make_grid(body,[p],{aid:1},{aid},width)
  newtables=list(body.iter(W+'tbl'))
  railtables=[t for t in body.findall(W+'tbl')if cf.cap(t)=='MainFitchContinuous']
  assert len(railtables)==2 and len(newtables)==10
  for t in railtables:
   tr=t.find(W+'tr');cells=tr.findall(W+'tc');assert len(cells)==2
   for j,c in enumerate(cells):
    edges={E.QName(e).localname for e in c.find(W+'tcPr/'+W+'tcBorders')if e.get(W+'val')=='single'}
    assert edges==({'right'}if j==0 else {'bottom'})
  assert [geom(t)for t in newtables if t not in railtables]==preserved_geometry
  local=b''.join(E.tostring(e,encoding='UTF-8',with_tail=True)for e in body)
  merged=local+locked
  result=wrap(merged,n);rsig=sig(result)
  # All prior paragraphs remain, in order; insertions occur precisely after specified anchors.
  insmap={r['after']:r['rows']for r in L['insertions']};expected=[]
  for k,_ in priorsig:
   expected.append((k,ex[k]))
   for aid,t in insmap.get(k,[]):expected.append((aid,t))
  assert rsig==expected and len(rsig)==190 and sum(bool(t)for k,t in rsig)==188
  assert auth(result)==auth(base)
  assert len(set(k for k,t in rsig))==len(rsig)
  outside=x[:lo]+x[hi:];outsideids=set(re.findall(rb'w14:paraId="([0-9a-fA-F]+)"',outside))
  assert not(set(k.encode()for k,t in rsig)&outsideids),('anchor collision',set(k.encode()for k,t in rsig)&outsideids)
  new=x[:lo]+merged+x[hi:];assert new[:lo]+old+new[lo+len(merged):]==x
  for _,e in E.iterparse(BytesIO(new),events=('end',)):e.clear()
  with ZipFile(a.output,'w')as o:
   o.comment=z.comment
   for i in z.infolist():o.writestr(copy.copy(i),new if i.filename=='word/document.xml'else z.read(i.filename))
  with ZipFile(a.output)as o:assert o.testzip()is None and all(o.read(i)==z.read(i)for i in z.namelist()if i!='word/document.xml')
 report={'source_sha256':a.source_sha,'candidate_sha256':SHA(a.output.read_bytes()),'before_slice_sha256':SHA(old),'after_slice_sha256':SHA(merged),'inverse_exact':True,'other_zip_parts_exact':True,'source_locks':sources,'proof_explanation_raw_sha256':SHA(locked),'prior_anchored_count':156,'new_anchored_count':190,'new_nonempty_count':188,'updated_rows':len(L['edits']),'insertions':34,'prior_unchanged_other_fitch_tables_geometry_exact':len(preserved_geometry),'old_main_table_scope_removed':True,'new_main_independent_single_row_rails':len(railtables),'old_total_tables':9,'new_total_tables':10,'authentic_bookmarks_fields_notes_exact':True,'removed_copied_index':indexinfo,'scientific_hold':L['semantic_hold'],'status':'isolated staged candidate; no final approval; actual visual/model pending'}
 a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k!='source_locks'},ensure_ascii=False))
if __name__=='__main__':main()
