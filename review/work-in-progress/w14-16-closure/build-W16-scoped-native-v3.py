#!/usr/bin/env python3
"""W16 scoped staged native builder. Prior b05 known exact; actual broad explanation LOCKED.
Does not certify final philosophy, visual, model or note-source quality."""
import argparse,copy,hashlib,json,re
from pathlib import Path
from zipfile import ZipFile
from io import BytesIO
from lxml import etree as E
import continuous_fitch as cf
W=cf.W;A=cf.P;M=cf.M
R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}'
SPACE='{http://www.w3.org/XML/1998/namespace}space'
TEXTID='{http://schemas.microsoft.com/office/word/2010/wordml}textId'
ID=W+'id'
DOC='word/document.xml';FN='word/footnotes.xml'
SHA=lambda x:hashlib.sha256(x).hexdigest()
PAT=rb'<w:p\b[^>]*w14:paraId="([0-9A-Fa-f]+)"'
def at(xml,k):
 m=list(re.finditer(rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>',xml))
 assert len(m)==1,(k,len(m))
 return m[0].start()
def ns(x):return next(E.iterparse(BytesIO(x),events=('start',)))[1].nsmap
def wrap(x,n):
 o=E.tostring(E.Element('fragment',nsmap=n))
 return E.fromstring(o[:-2]+b'>'+x+b'</fragment>')
def pack(x):return b''.join(E.tostring(e,encoding='UTF-8',with_tail=True)for e in x)
def text(p):return ''.join(t.text or '' for t in p.iter()if t.tag in (W+'t',M+'t'))
def pars(x):return {p.get(A):p for p in x.iter(W+'p')if p.get(A)}
def sig(x):return [(p.get(A),text(p))for p in x.iter(W+'p')if p.get(A)]
def auth(x):
 tags={W+'bookmarkStart',W+'bookmarkEnd',W+'fldChar',W+'instrText',W+'endnoteReference'}
 return sorted((e.tag,tuple(sorted(e.attrib.items())),e.text or '')for e in x.iter()if e.tag in tags)
def geom(t):
 q=copy.deepcopy(t)
 for e in q.iter():
  if e.tag in {W+'t',M+'t'}:e.text='';e.attrib.pop(SPACE,None)
 return SHA(E.tostring(q,method='c14n',exclusive=True))
def replace(p,t,note_prefix=None,note_body=False):
 assert not list(p.iter(M+'oMath'))
 slots=list(p.iter(W+'t'))
 assert slots
 def fill(group,value):
  assert group or not value
  if not group:return
  i=next((i for i,s in enumerate(group)if s.text),0)
  for j,s in enumerate(group):
   s.text=value if i==j else ''
   if s.text and (s.text[0].isspace()or s.text[-1].isspace()):s.set(SPACE,'preserve')
 if note_body:
  assert len(list(p.iter(W+'footnoteRef')))==1
  fill(slots,t)
 else:
  reference=list(p.iter(W+'footnoteReference'))
  if not reference:fill(slots,t)
  else:
   assert len(reference)==1
   before=[];after=[];seen=False
   for e in p.iter():
    if e is reference[0]:seen=True
    elif e.tag==W+'t':(after if seen else before).append(e)
   if any((e.text or '').strip()for e in after):
    assert note_prefix and t.startswith(note_prefix),('Midparagraph note needs reviewed exact source phrase',p.get(A))
    assert before and after
    fill(before,note_prefix);fill(after,t[len(note_prefix):])
   else:fill(before,t);fill(after,'')
 assert text(p)==t
def new_para(template,aid,t):
 p=copy.deepcopy(template);p.set(A,aid);p.set(TEXTID,'77777777')
 # Only new paragraph: copy an actual long-text run, never source heading label/footnote/field run.
 runs=[r for r in p.iter(W+'r') if r.find(W+'t') is not None and text(r).strip()]
 assert runs
 run=copy.deepcopy(max(runs,key=lambda r:len(text(r))))
 for e in list(run):
  if e.tag!=W+'rPr':run.remove(e)
 te=E.SubElement(run,W+'t');te.text=t
 if t and (t[0].isspace()or t[-1].isspace()):te.set(SPACE,'preserve')
 for e in list(p):
  if e.tag!=W+'pPr':p.remove(e)
 p.append(run);assert text(p)==t
 pr=p.find(W+'pPr')
 if pr is None:pr=E.Element(W+'pPr');p.insert(0,pr)
 for edge in pr.findall(W+'pBdr'):pr.remove(edge)
 cf.prop(pr,'keepNext',val=0);cf.prop(pr,'keepLines',val=1);cf.order(pr,cf.PO)
 return p
def top(container,p):
 e=p
 while e.getparent()is not container:e=e.getparent();assert e is not None
 if e is not p:
  # If source is enclosed in a table, insertion after the table is safe only for its last anchored paragraph.
  assert sig(e)[-1][0]==p.get(A),('Target is internal row of existing Fitch table',p.get(A))
 return e
def refs(root):return [e.get(ID)for e in root.iter(W+'footnoteReference')]
def check_source(x,required):
 expected={k:v for group in required.values()for k,v in group.items()}
 found={};width=None
 for _,p in E.iterparse(BytesIO(x),events=('end',),tag=(W+'p',W+'sectPr')):
  if p.tag==W+'p':
   if p.get(A)in expected:
    assert p.get(A)not in found;found[p.get(A)]=text(p)
  else:
   pg=p.find(W+'pgSz');mar=p.find(W+'pgMar')
   if pg is not None and mar is not None:
    width=int(pg.get(W+'w'))-int(mar.get(W+'left'))-int(mar.get(W+'right'))
  p.clear()
 assert expected==found,('Exact source dependency not present',[(k,expected[k],found.get(k))for k in expected if expected[k]!=found.get(k)])
 assert width
 return {k:SHA(v.encode())for k,v in found.items()},width
def main():
 ap=argparse.ArgumentParser()
 for k in ('source','prior','ledger','notes-reviewed','output','report'):
  ap.add_argument('--'+k,type=Path,required=True)
 ap.add_argument('--source-sha',required=True);a=ap.parse_args()
 assert a.output not in (a.source,a.prior)
 L=json.loads(a.ledger.read_text());S=L['scope'];NR=json.loads(a.notes_reviewed.read_text())
 assert SHA(a.source.read_bytes())==a.source_sha and SHA(a.prior.read_bytes())==S['prior_sha']
 # Note review file must explicitly record all seven notes and source association.
 with ZipFile(a.source)as z,ZipFile(a.prior)as q:
  x=z.read(DOC);y=q.read(DOC);n,yn=ns(x),ns(y)
  sources,width=check_source(x,L['required_sources'])
  lo,lk,hi=[at(x,S[k])for k in ('start','proof_explanation_start','end')]
  plo,plk,pafter,phi=[at(y,S[k])for k in ('start','proof_explanation_start','prior_lock_end_exclusive','end')]
  old=x[lo:hi];lock=x[lk:hi];prior=y[plo:phi]
  assert SHA(old)==S['current_slice_sha256'] and SHA(lock)==S['current_locked_sha256']
  current=wrap(x[lo:lk],n);locked=wrap(lock,n);pfx=wrap(y[plo:plk],yn);sfx=wrap(y[pafter:phi],yn)
  oldmap=pars(current);cmap={**pars(pfx),**pars(sfx)}
  assert len(oldmap)==219 and len(pars(locked))==10
  assert len(cmap)==328 and set(oldmap)<=set(cmap) and len(sig(pfx)+sig(sfx))==len(cmap)
  lockmap=dict(sig(locked));assert lockmap==dict(L['locked'])
  for v in L['edits']:
   assert text(oldmap[v['anchor']])==v['before']
   assert text(cmap[v['anchor']])==v['prior_b05']
  for v in L['retained']:
   k,t=v;assert text(oldmap[k])==t==text(cmap[k])
  for v in L['inserted']:
   k=v['anchor'];assert k not in oldmap and text(cmap[k])==v['prior_b05']
  assert auth(current)==auth(pfx),('Unexpected existing authority markup',auth(current),auth(pfx))
  assert not auth(sfx),('Unexpected cloned authority bookmarks or fields in appended doctrine signal',auth(sfx))
  outside=x[:lo]+x[hi:];outsideids=set(re.findall(PAT,outside));allincoming=set(k.encode()for k in list(cmap)+list(lockmap)+[r['anchor']for r in L['new_insertions']])
  assert not outsideids&allincoming,('Document-wide anchor collision',outsideids&allincoming)
  old_geometry=[geom(t)for root in (pfx,sfx)for t in root.iter(W+'tbl')]
  prior_refs=refs(pfx)+refs(sfx);current_refs=refs(current)
  assert not current_refs and not refs(locked)
  assert set(prior_refs)=={str(k)for k in range(81,88)}and len(prior_refs)==7
  note_before=z.read(FN);note_prior=q.read(FN)
  F=E.fromstring(note_before);P=E.fromstring(note_prior)
  oldnote={e.get(ID):e for e in F.findall(W+'footnote')}
  priornote={e.get(ID):e for e in P.findall(W+'footnote')}
  assert set(NR)==set(prior_refs)
  recorded={}
  smallest=max(int(k)for k in oldnote if k is not None)+1
  note_ids_global=set(p.get(A)for p in F.iter(W+'p')if p.get(A))|set(k.decode()for k in outsideids|allincoming)
  notes={}
  for j,k in enumerate(sorted(prior_refs,key=int)):
   nd=copy.deepcopy(priornote[k]);expected=NR[k]
   ref_anchor=next(p.get(A)for p in [*pfx.iter(W+'p'),*sfx.iter(W+'p')]if any(e.get(ID)==k for e in p.iter(W+'footnoteReference')))
   assert expected['source_anchor']==ref_anchor and expected['before_text']==text(nd)
   assert expected['prior_note_paraId'] in {p.get(A)for p in nd.iter(W+'p')}
   assert expected.get('source_reviewed')is True and expected.get('source')
   if expected['after_text']!=expected['before_text']:
    pp=list(nd.iter(W+'p'));assert len(pp)==1
    replace(pp[0],expected['after_text'],note_body=True)
   aidset={p.get(A)for p in nd.iter(W+'p')if p.get(A)}
   assert not aidset&note_ids_global,('Note paragraph ID collision; requires declared remapping',aidset&note_ids_global)
   note_ids_global|=aidset
   if any(k.startswith(R)for e in nd.iter()for k in e.attrib):
    assert False,('Incoming note uses external relationship; explicit review needed',ref_anchor)
   nk=str(smallest+j);nd.set(ID,nk);notes[k]=nd
   recorded[k]=dict(new_note_id=nk,source_anchor=ref_anchor,old_text=expected['before_text'],new_text=expected['after_text'],source=expected['source'])
  # Apply text edits before remap; references stay at paragraph terminal or fail closed.
  for r in L['edits']+L['inserted']:
   p=cmap[r['anchor']]
   if text(p)!=r['after']:
    rid=refs(p);prefix=NR[rid[0]].get('new_prefix')if rid else None
    replace(p,r['after'],note_prefix=prefix)
  assert [geom(t)for root in (pfx,sfx)for t in root.iter(W+'tbl')]==old_geometry
  for root in (pfx,sfx):
   for e in root.iter(W+'footnoteReference'):e.set(ID,recorded[e.get(ID)]['new_note_id'])
  append_notes=b''.join(E.tostring(notes[k],encoding='UTF-8')for k in sorted(notes,key=int))
  closing=b'</w:footnotes>';assert note_before.count(closing)==1
  note_after=note_before.replace(closing,append_notes+closing,1)
  assert note_after.replace(append_notes,b'',1)==note_before
  for r in L['new_insertions']:
   aid=r['anchor'];p=cmap[r['after_anchor']];host=pfx if p.getroottree().getroot()is pfx else sfx
   anchor=top(host,p)
   # repeated insertions after same anchor are kept in ledger sequence without reversing
   if 'last' not in locals():last={}
   anchor=last.get(r['after_anchor'],anchor)
   fresh=new_para(p,aid,r['after']);host.insert(host.index(anchor)+1,fresh);last[r['after_anchor']]=fresh;cmap[aid]=fresh
  # 100ب–ج is one explicit reductio; the result remains outside.
  apids=['7D630102','7D630103'];ps=[cmap[k]for k in apids]
  assert all(p.getparent()is pfx for p in ps)
  rail=cf.make_grid(pfx,ps,{k:1 for k in apids},{apids[0]},width)
  for i,tr in enumerate(rail.findall(W+'tr')):
   cells=tr.findall(W+'tc');assert len(cells)==2
   for j,c in enumerate(cells):
    edges={E.QName(e).localname for e in c.find(W+'tcPr/'+W+'tcBorders')if e.get(W+'val')=='single'}
    expected={'right'}if j==0 else ({'bottom'}if i==0 else set())
    assert edges==expected,(i,j,edges,expected)
  merged=pack(pfx)+lock+pack(sfx)
  result=wrap(merged,n);expected=[]
  by_anchor={}
  for r in L['new_insertions']:by_anchor.setdefault(r['after_anchor'],[]).append((r['anchor'],r['after']))
  target=dict((r['anchor'],r['after'])for r in L['edits']+L['inserted'])
  # Candidate expected order is prior b05, with actual locked block substituted and new rows inserted at exact anchors.
  for k,t in sig(wrap(prior,yn)):
   expected.append((k,lockmap.get(k,target.get(k,t))))
   expected.extend(by_anchor.get(k,[]))
  actual=sig(result);assert actual==expected and len(actual)==353
  assert sum(bool(t.strip())for k,t in actual)==348
  assert auth(result)==sorted(auth(current)+auth(locked))
  assert set(refs(result))=={v['new_note_id']for v in recorded.values()}
  new=x[:lo]+merged+x[hi:];assert new[:lo]+old+new[lo+len(merged):]==x
  assert lock in merged and merged.count(lock)==1
  for _,e in E.iterparse(BytesIO(new),events=('end',)):e.clear()
  ff=E.fromstring(note_after);assert len(ff.findall(W+'footnote'))==len(oldnote)+7
  with ZipFile(a.output,'w')as o:
   o.comment=z.comment
   for i in z.infolist():o.writestr(copy.copy(i),new if i.filename==DOC else note_after if i.filename==FN else z.read(i.filename))
  with ZipFile(a.output)as o:
   assert o.testzip()is None and all(o.read(i)==z.read(i)for i in z.namelist()if i not in {DOC,FN})
   assert o.read(DOC)==new and o.read(FN)==note_after
  report=dict(status='Provisional W16 candidate; actual visual, all model and scientific holds remain',source_sha=a.source_sha,output_sha=SHA(a.output.read_bytes()),old_scope_sha=SHA(old),prior_scope_sha=SHA(prior),new_scope_sha=SHA(merged),locked_raw_sha=SHA(lock),original_anchors=229,prior_anchors=338,new_anchors=353,proposed_nonblank_anchored=348,source_locks=sources,notes=recorded,exact_inverse_document=True,exact_inverse_footnotes=True,other_parts_exact=True,old_geometry_unchanged_before_addition=True,new_rail=apids,holds=L['holds'])
  a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2));print(report)
if __name__=='__main__':main()
