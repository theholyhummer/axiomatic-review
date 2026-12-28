#!/usr/bin/env python3
"""W15 provisional scope pilot. Keeps actual broad explanation byte-for-byte.
Required W14 source already merged; this is not final acceptance."""
import argparse,hashlib,json,copy,re
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from io import BytesIO
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}'
sha=lambda x:hashlib.sha256(x).hexdigest()
pat=rb'<w:p\b[^>]*w14:paraId="([0-9A-Fa-f]+)"'
def at(x,k):
 m=list(re.finditer(rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>',x))
 assert len(m)==1,(k,len(m))
 return m[0].start()
def ns(x):return next(E.iterparse(BytesIO(x),events=('start',)))[1].nsmap
def wrap(x,n):
 o=E.tostring(E.Element('fragment',nsmap=n))
 return E.fromstring(o[:-2]+b'>'+x+b'</fragment>')
def text(p):return ''.join(t.text or '' for t in p.iter() if t.tag in (W+'t',M+'t'))
def paragraphs(x):return {p.get(A):p for p in x.iter(W+'p')if p.get(A)}
def replace(p,t):
 assert not list(p.iter(M+'oMath')) and not list(p.iter(W+'footnoteReference'))
 sl=list(p.iter(W+'t'));i=next(i for i,s in enumerate(sl)if s.text)
 for j,s in enumerate(sl):
  s.text=t if i==j else ''
  if s.text and (s.text[0].isspace() or s.text[-1].isspace()):s.set('{http://www.w3.org/XML/1998/namespace}space','preserve')
 assert text(p)==t
def audit(p):
 return sorted((e.tag,tuple(sorted(e.attrib.items())),e.text or '') for e in p.iter() if e.tag in {W+'bookmarkStart',W+'bookmarkEnd',W+'fldChar',W+'instrText',W+'footnoteReference',W+'endnoteReference'})
def geometry(p):
 q=copy.deepcopy(p)
 for e in q.iter():
  if e.tag in {W+'t',M+'t'}:
   e.text='';e.attrib.pop('{http://www.w3.org/XML/1998/namespace}space',None)
 return sha(E.tostring(q,method='c14n'))
def main():
 ap=argparse.ArgumentParser()
 for a in ('source','prior','ledger','output','report'):ap.add_argument('--'+a,type=Path,required=True)
 ap.add_argument('--source-sha',required=True);a=ap.parse_args()
 assert a.output not in (a.source,a.prior)
 D=json.loads(a.ledger.read_text());S=D['scope']
 assert sha(a.source.read_bytes())==a.source_sha and sha(a.prior.read_bytes())==S['prior_sha']
 with ZipFile(a.source)as z,ZipFile(a.prior)as q:
  x=z.read('word/document.xml');y=q.read('word/document.xml')
  n,yn=ns(x),ns(y)
  for aid,wanted in D['required_w14_source']:
   h=at(x,aid);m=re.match(rb'<w:p\b[^>]*>.*?</w:p>',x[h:],re.S);assert m
   p=wrap(m.group(),n)[0]
   assert text(p)==wanted,('Required W14 actual step not in host',aid)
  lo,lock,hi=[at(x,S[k]) for k in ('start','proof_explanation_start','end')]
  plo,plock,phi=[at(y,S[k]) for k in ('start','proof_explanation_start','end')]
  old=x[lo:hi];raw=x[lock:hi];prior=y[plo:phi]
  assert sha(old)==S['current_slice_sha256'] and sha(prior)==S['prior_slice_sha256']
  assert sha(raw)==S['locked_sha256']
  current=wrap(x[lo:lock],n);candidate=wrap(y[plo:plock],yn)
  c,p=paragraphs(current),paragraphs(candidate)
  assert len(c)==S['current_unlocked_anchor_count'] and len(p)==S['prior_unlocked_anchor_count']
  assert set(c)<=set(p)
  assert len(list(re.findall(pat,y[plo:plock])))==len(p)
  assert not set(k.encode() for k in p)&set(re.findall(pat,x[:lo]+x[lock:]))
  expect={r['anchor']:r['after']for r in D['edits']+D['inserted']}
  for r in D['edits']:
   aid=r['anchor'];assert text(c[aid])==r['before'] and text(p[aid])==r['prior_b05']
  for r in D['retained']:
   aid,t=r;assert text(c[aid])==t==text(p[aid])
  for r in D['inserted']:
   aid=r['anchor'];assert aid not in c and text(p[aid])==r['prior_b05']
  # Prior's copied table-of-contents artifacts must not duplicate actual front index.
  idx=p['4F73D4E0'];starts=[(e.get(W+'id'),e.get(W+'name'))for e in idx.iter(W+'bookmarkStart')]
  assert {k for k,v in starts}=={'2479','2480'},starts
  for tag in (W+'bookmarkStart',W+'bookmarkEnd',W+'fldChar',W+'instrText'):
   for e in list(idx.iter(tag)):e.getparent().remove(e)
  # Actual source itself has same known accidental artifacts in scope; normalize both for comparison.
  ci=c['4F73D4E0']
  old_idx_starts=[(e.get(W+'id'),e.get(W+'name'))for e in ci.iter(W+'bookmarkStart')]
  assert {k for k,v in old_idx_starts}=={'2479','2480'},old_idx_starts
  for tag in (W+'bookmarkStart',W+'bookmarkEnd',W+'fldChar',W+'instrText'):
   for e in list(ci.iter(tag)):e.getparent().remove(e)
  assert audit(current)==audit(candidate),('Unintended authority fields or notes',audit(current),audit(candidate))
  shapes=[geometry(t)for t in candidate.iter(W+'tbl')]
  for aid,t in expect.items():
   if text(p[aid])!=t:replace(p[aid],t)
  assert [geometry(t)for t in candidate.iter(W+'tbl')]==shapes
  # make sure all used styles and relation IDs are already present in the receiving package.
  styles=E.fromstring(z.read('word/styles.xml'));available={e.get(W+'styleId')for e in styles.iter(W+'style')}
  used={e.get(W+'val')for e in candidate.iter()if e.tag in {W+'pStyle',W+'rStyle',W+'tblStyle'}}
  assert used<=available,used-available
  rels=E.fromstring(z.read('word/_rels/document.xml.rels'))
  ids={e.get('Id')for e in rels}
  linked={v for e in candidate.iter()for k,v in e.attrib.items()if k.startswith(R)}
  assert linked<=ids,linked-ids
  assert not list(candidate.iter(W+'footnoteReference')) and not list(candidate.iter(W+'endnoteReference'))
  xml=E.tostring(candidate,encoding='utf-8')
  body=xml[xml.index(b'>')+1:xml.rfind(b'</fragment>')]
  new=body+raw
  out=x[:lo]+new+x[hi:]
  assert out[:lo]+old+out[lo+len(new):]==x
  assert sha(out[lo+len(body):lo+len(new)])==S['locked_sha256']
  check=wrap(body,n);assert {k:text(v)for k,v in paragraphs(check).items()}=={k:text(v)for k,v in p.items()}
  with ZipFile(a.output,'w')as zz:
   for info in z.infolist():zz.writestr(copy.copy(info),out if info.filename=='word/document.xml' else z.read(info.filename))
  with ZipFile(a.output)as zz:
   assert all(z.read(k)==zz.read(k)for k in z.namelist()if k!='word/document.xml')
   assert zz.read('word/document.xml')==out
  report=dict(status='Provisional W15 native only; t13/t14 and all final gates remain hold',source_sha=a.source_sha,output_sha=sha(a.output.read_bytes()),old_scope_sha=sha(old),new_scope_sha=sha(new),locked_sha=sha(raw),scope_existing_edits=len(D['edits']),insertions=len(D['inserted']),retained=len(D['retained']),locked=len(D['locked']),prior_geometry_tables=len(shapes),geometry_preserved=True,source_gate=D['required_w14_source'],index_artifacts_removed=starts,exact_inverse=True,outside_zip_exact=True,hold=D['holds'])
  a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2));print(report)
if __name__=='__main__':main()
