#!/usr/bin/env python3
"""W19 exact scoped rebase; accepts the recovered prior pilot, refuses changed live scope.
Only emits an isolated DOCX/report, no Git operations. Uses existing continuous_fitch.py."""
import argparse, copy, hashlib, json, re
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import continuous_fitch as cf
W=cf.W; A=cf.P; M=cf.M
SHA=lambda b:hashlib.sha256(b).hexdigest()
def at(x,k):
 p=re.compile(rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>')
 a=list(p.finditer(x));assert len(a)==1,(k,len(a))
 return a[0].start()
def txt(p):return ''.join(c.text or '' for c in p.iter() if c.tag in (W+'t',M+'t'))
def nsmap(x):
 for _,e in E.iterparse(BytesIO(x),events=('start',)):
  return e.nsmap
def wrap(x,ns):
 root=E.Element('fragment',nsmap=ns)
 b=E.tostring(root);assert b.endswith(b'/>')
 return E.fromstring(b[:-2]+b'>'+x+b'</fragment>')
def props_equal_blob(x):
 return sorted((x.tag,tuple(sorted(x.attrib.items())),x.text or '') for x in x.iter() if x.tag in {W+'bookmarkStart',W+'bookmarkEnd',W+'fldChar',W+'instrText',W+'footnoteReference',W+'endnoteReference'})
def signature(root):
 return [(p.get(A),txt(p)) for p in root.iter(W+'p') if p.get(A)]
def actual_locks(xml,variants):
 allowed={}
 for host,entries in variants.items():
  for k,(h,t) in entries.items():
   assert SHA(t.encode())==h,(host,k)
   allowed.setdefault(k,set()).add(h)
 found={}
 for _,p in E.iterparse(BytesIO(xml),events=('end',),tag=(W+'p',W+'sectPr')):
  if p.tag==W+'sectPr':
   pg=p.find(W+'pgSz');mar=p.find(W+'pgMar')
   if pg is not None and mar is not None:
    width=int(pg.get(W+'w'))-int(mar.get(W+'left'))-int(mar.get(W+'right'))
   p.clear();continue
  k=p.get(A)
  if k in allowed:
   assert k not in found,('duplicate source',k)
   found[k]=SHA(txt(p).encode())
  p.clear()
 assert found.keys()==allowed.keys(),('missing source anchors',set(allowed)-set(found))
 for k,v in found.items():assert v in allowed[k],('changed source anchor; revalidate exact text before updating locks',k,v)
 return found,width
def replace_text(p,new):
 t=list(p.iter(W+'t'));assert t
 assert not list(p.iter(M+'oMath')) and not list(p.iter(W+'footnoteReference')) and not list(p.iter(W+'endnoteReference'))
 i=next(i for i,s in enumerate(t) if s.text)
 for j,s in enumerate(t):
  s.text=new if j==i else ''
  if s.text and (s.text[0].isspace() or s.text[-1].isspace()):s.set('{http://www.w3.org/XML/1998/namespace}space','preserve')
 assert txt(p)==new
def strip_copied_index(p):
 expected=[('2481','FrontIndexTerms'),('2482','_Toc241424905')]
 actual=[(x.get(W+'id'),x.get(W+'name')) for x in p.iter(W+'bookmarkStart')]
 assert actual==expected,actual
 ends=[x.get(W+'id') for x in p.iter(W+'bookmarkEnd')];assert set(ends)=={'2481','2482'}
 fields=list(p.iter(W+'fldChar'));assert [x.get(W+'fldCharType') for x in fields]==['begin','end']
 instr=list(p.iter(W+'instrText'));assert len(instr)==1
 info={"bookmark_starts":actual,"fields":[x.get(W+'fldCharType') for x in fields],"field_code":instr[0].text}
 for tag in [W+'bookmarkStart',W+'bookmarkEnd',W+'fldChar',W+'instrText']:
  for x in list(p.iter(tag)):x.getparent().remove(x)
 assert not any(x.tag in {W+'bookmarkStart',W+'bookmarkEnd',W+'fldChar',W+'instrText'} for x in p.iter())
 return info
def main():
 ap=argparse.ArgumentParser()
 ap.add_argument('--source',type=Path,required=True);ap.add_argument('--source-sha',required=True)
 ap.add_argument('--prior',type=Path,required=True);ap.add_argument('--ledger',type=Path,required=True)
 ap.add_argument('--source-locks',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);ap.add_argument('--report',type=Path,required=True)
 a=ap.parse_args(); assert a.output!=a.source and a.output!=a.prior
 L=json.loads(a.ledger.read_text());S=L['scope'];assert SHA(a.source.read_bytes())==a.source_sha
 assert SHA(a.prior.read_bytes())==S['prior_docx_sha']
 with ZipFile(a.source) as z,ZipFile(a.prior) as q:
  x=z.read('word/document.xml');y=q.read('word/document.xml')
  anchors,width=actual_locks(x,json.loads(a.source_locks.read_text()))
  lo,hi=at(x,S['start']),at(x,S['end_exclusive'])
  plo,phi=at(y,S['start']),at(y,S['end_exclusive'])
  old=x[lo:hi];prior=y[plo:phi]
  assert SHA(old)==S['broad_slice_sha256'] and SHA(prior)==S['prior_layout_slice_sha256']
  lockstart=at(x,'79AB1380');plockstart=at(y,'79AB1380')
  locked=x[lockstart:hi]
  ns=nsmap(x);yns=nsmap(y)
  initial=wrap(old,ns);previous=wrap(prior,yns);body=wrap(y[plo:plockstart],yns)
  old_sig=signature(initial);prev_sig=signature(previous)
  assert len(old_sig)==150 and len(prev_sig)==157
  expected=dict(prev_sig)
  src=dict(old_sig)
  for r in L['locks']:
   assert expected[r['anchor']]==r['prior'] and src[r['anchor']]==r['expected']
   expected[r['anchor']]=r['expected']
  index_artifacts=strip_copied_index(next(p for p in body.iter(W+'p') if p.get(A)=='743626A4'))
  by={p.get(A):p for p in body.iter(W+'p') if p.get(A)}
  assert len(by)==149
  for r in L['changes']:
   k=r['anchor'];p=by[k]
   assert txt(p)==r['before'],('unexpected prior wording',k)
   replace_text(p,r['after'])
   expected[k]=r['after']
  for r in L['retained']:assert txt(by[r['anchor']])==r['text']
  # Unwrap ONLY old W19 Fitch tables; all authentic proof paragraphs/IDs retained.
  # No notes/math or anchors from empty rail-cell paragraphs are removed.
  old_tables=list(body.findall(W+'tbl'));assert len(old_tables)==7
  for t in old_tables:
   atidx=body.index(t)
   real=[p for p in t.iter(W+'p') if p.get(A)]
   for p in t.iter(W+'p'):
    if not p.get(A):assert not txt(p),('nonempty unanchored rail content',txt(p))
   for i,p in enumerate(real):
    p.getparent().remove(p);body.insert(atidx+i,p);cf.text_format(p)
   body.remove(t)
  stepmap={}
  for p in body.findall(W+'p'):
   m=re.match(r'^\s*(\d+)\s',txt(p))
   if m:
    n=int(m.group(1));assert n not in stepmap
    stepmap[n]=p
  assert sorted(stepmap)==list(range(1,72))
  iv=[tuple(t) for g in L['fitch_intervals'] for t in g['intervals']]
  depth={};starts=set()
  for n,p in stepmap.items():
   active=[(s,e) for s,e in iv if s<=n<e]
   if active:
    depth[p.get(A)]=len(active)
    if any(s==n for s,e in active):starts.add(p.get(A))
  g=[];groups=[]
  for p in list(body):
   if p.tag==W+'p' and p.get(A) in depth:g.append(p)
   elif g:groups.append(g);g=[]
  if g:groups.append(g)
  for g in groups:cf.make_grid(body,g,depth,starts,width)
  audit={}
  for t in body.findall(W+'tbl'):
   assert cf.cap(t)=='MainFitchContinuous'
   for tr in t.findall(W+'tr'):
    cells=tr.findall(W+'tc');p=next(p for p in cells[-1].iter(W+'p') if p.get(A));k=p.get(A)
    assert k not in audit and len(cells)-1==depth[k]
    for j,c in enumerate(cells):
     edges={E.QName(e).localname for e in c.find(W+'tcPr/'+W+'tcBorders') if e.get(W+'val')=='single'}
     wanted=({'right'} if j<len(cells)-1 else set()) | ({'bottom'} if k in starts and j==len(cells)-1 else set())
     assert edges==wanted,(k,j,edges,wanted)
    audit[k]={'depth':depth[k],'opening':k in starts}
  assert set(audit)==set(depth)
  # Local serialization only. Proof-explanation XML appended byte-for-byte from live source.
  local=b''.join(E.tostring(c,encoding='UTF-8',with_tail=True) for c in body)
  new_slice=local+locked
  new_root=wrap(new_slice,ns)
  after_sig=signature(new_root)
  assert after_sig==[(k,expected[k]) for k,_ in prev_sig]
  assert props_equal_blob(new_root)==props_equal_blob(initial)
  assert len(set(k for k,_ in after_sig))==len(after_sig)
  outside=x[:lo]+x[hi:]
  outsideids=set(re.findall(rb'w14:paraId="([0-9A-Fa-f]+)"',outside))
  assert not (set(k.encode() for k,_ in after_sig)&outsideids)
  new_xml=x[:lo]+new_slice+x[hi:]
  assert new_xml[:lo]+old+new_xml[lo+len(new_slice):]==x
  for _,e in E.iterparse(BytesIO(new_xml),events=('end',)):e.clear()
  with ZipFile(a.output,'w') as o:
   o.comment=z.comment
   for i in z.infolist():o.writestr(copy.copy(i),new_xml if i.filename=='word/document.xml' else z.read(i.filename))
  with ZipFile(a.output)as o:
   assert o.testzip()is None and all(o.read(i)==z.read(i)for i in z.namelist()if i!='word/document.xml')
 report={'source_sha256':a.source_sha,'candidate_sha256':SHA(a.output.read_bytes()),'before_slice_sha256':SHA(old),'after_slice_sha256':SHA(new_slice),'inverse_document_xml_exact':True,'all_other_zip_parts_exact':True,'source_locks':anchors,'proof_explanation_raw_sha256':SHA(locked),'old_anchored_rows':len(old_sig),'new_anchored_rows':len(after_sig),'old_nonempty_rows':sum(bool(t)for k,t in old_sig),'new_nonempty_rows':sum(bool(t)for k,t in after_sig),'changed_text_rows':len(L['changes']),'added_prior_rows':7,'retained_heading_rows':len(L['retained']),'locked_proof_explanation_rows':len(L['locks']),'authentic_bookmarks_fields_and_notes_exact':True,'removed_copied_index_artifacts':index_artifacts,'old_fitch_tables':len(old_tables),'new_fitch_tables':len(groups),'fitch_rows':len(audit),'fitch_openings':len(starts),'fitch_by_anchor':audit,'actual_native_geometry_verified_xml':True,'visual_render_pending':True,'model_gate_pending':True,'status':'isolated candidate only; no final acceptance'}
 a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k not in ('source_locks','fitch_by_anchor')},ensure_ascii=False))
if __name__=='__main__':main()
