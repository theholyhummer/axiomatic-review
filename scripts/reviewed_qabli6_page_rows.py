"""Qabli 6 row 16 page-safe continuation. Strict late geometry; inverse before replay."""
from copy import deepcopy
from lxml import etree as E
from pathlib import Path
from collections import Counter
import json,hashlib
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
IDS=('13815D7F','64EC8223','604970F9','7C7FEEC0','52F723F9','6E2BFAC5','28404650')
TRUNK='2863B0C6';AFTER='44D63085'
F=Path(__file__).resolve().parent
REVIEW=F if (F/'reviewed-qabli6-page-rows.json').exists() else F.parent/'review'
MANIFEST=REVIEW/'reviewed-qabli6-page-rows.json'
SNAPSHOT=REVIEW/'qabli6-page-rows-old-row16.xml'
PRE_SNAPSHOT=REVIEW/'qabli6-page-rows-old-row16-pre-schema.xml'
def sha(x):return hashlib.sha256(x).hexdigest()
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption')
 return x.get(W+'val') if x is not None else None
def anchors(x):return [p.get(A) for p in x.iter(W+'p') if p.get(A)]
def edges(c):return sorted(E.QName(e).localname for e in c.findall(W+'tcPr/'+W+'tcBorders/*') if e.get(W+'val') not in ('nil','none'))
def mask(x):
 y=deepcopy(x)
 for t in y.iter(W+'t'):
  if t.text:t.text='__PAYLOAD__'
 return sha(E.tostring(y,method='c14n',exclusive=True))
def counts(r):return Counter(cap(t) for t in r.iter(W+'tbl'))
def locate(r):
 pp=[x for x in r.iter(W+'p') if x.get(A)==TRUNK];assert len(pp)==1
 tr=next(pp[0].iterancestors(W+'tr'));t=tr.getparent();assert cap(t)=='QabliFitch'
 rows=t.findall(W+'tr');i=rows.index(tr)+1
 assert anchors(rows[i-1])==[TRUNK]
 return t,i,rows
def setcap(t,c):t.find(W+'tblPr/'+W+'tblCaption').set(W+'val',c)
def cant(tr):
 pr=tr.find(W+'trPr')
 if pr is None:pr=E.Element(W+'trPr');tr.insert(0,pr)
 if pr.find(W+'cantSplit') is None:E.SubElement(pr,W+'cantSplit')
def rebuild(old):
 assert anchors(old)==list(IDS)
 orig=[n.text for n in old.iter(W+'t') if n.text]
 assert [edges(c) for c in old.findall(W+'tc')]==[[],['right'],['right'],[]]
 host=old.findall(W+'tc')[-1]; h,div,merge=host.findall(W+'tbl');assert [cap(t) for t in (h,div,merge)]==['QabliDivisionConnector','QabliExhaustiveDivision','QabliDivisionConnector']
 row=div.find(W+'tr');rc,lc=row.findall(W+'tc')
 rp=rc.find(W+'tbl');lp=lc.find(W+'tbl')
 assert cap(rp)==cap(lp)=='QabliDivisionBranchProof'
 assert anchors(rp)==list(IDS[:1]) and anchors(lp)==list(IDS[1:])
 assert len(lp.findall(W+'tr'))==6
 out=[]
 for k in range(6):
  new=deepcopy(old);cant(new);nc=new.findall(W+'tc')[-1]
  ch,bd,cm=nc.findall(W+'tbl')
  rr,ll=bd.find(W+'tr').findall(W+'tc')
  rproof=rr.find(W+'tbl');lproof=ll.find(W+'tbl')
  for j,tr in enumerate(list(lproof.findall(W+'tr'))):
   if j!=k:lproof.remove(tr)
   else:cant(tr)
  cant(bd.find(W+'tr'))
  if k==0:cant(rproof.find(W+'tr'))
  else:
   nc.remove(ch);rr.remove(rproof)
   setcap(bd,'QabliDivisionContinuationPair');setcap(lproof,'QabliDivisionContinuationProof')
  if k!=5:nc.remove(cm)
  assert [edges(c) for c in new.findall(W+'tc')]==[[],['right'],['right'],[]]
  assert anchors(new)==([IDS[0],IDS[1]] if k==0 else [IDS[k+1]])
  out.append(new)
 assert orig==[n.text for x in out for n in x.iter(W+'t') if n.text]
 return out
def forward(r,m=None):
 t,i,rows=locate(r);old=rows[i];assert anchors(rows[i+1])==[AFTER]
 if m:
  assert mask(old)==m['old_masked_sha']
  assert [n.text for n in old.iter(W+'t') if n.text]==m['new_row_slots']
 new=rebuild(old)
 if m:assert [mask(x) for x in new]==m['new_masked_sha']
 pos=t.index(old);t.remove(old)
 for j,x in enumerate(new):t.insert(pos+j,x)
 return old,new
def inverse(r,m):
 t,i,rows=locate(r);window=rows[i:i+6]
 assert [mask(x) for x in window]==m['new_masked_sha']
 assert [n.text for x in window for n in x.iter(W+'t') if n.text]==m['new_row_slots']
 assert anchors(rows[i+6])==[AFTER]
 old=E.fromstring((PRE_SNAPSHOT if m.get('stage')=='pre_schema' else SNAPSHOT).read_bytes())
 assert mask(old)==m['old_masked_sha']
 texts={p.get(A):[n.text for n in p.iter(W+'t') if n.text] for x in window for p in x.iter(W+'p') if p.get(A)}
 for p in old.iter(W+'p'):
  key=p.get(A)
  if key:
   ns=[n for n in p.iter(W+'t') if n.text];assert len(ns)==len(texts[key])
   for n,v in zip(ns,texts[key]):n.text=v
 pos=t.index(window[0])
 for x in window:t.remove(x)
 t.insert(pos,old)
def serial(r):return E.tostring(r,encoding='UTF-8',xml_declaration=True,standalone=True)
def load():
 m=json.loads(MANIFEST.read_text(encoding='utf-8'))
 assert m['branch_anchors']==list(IDS) and m['trunk_anchor']==TRUNK and m['synthesis_anchor']==AFTER
 assert sha(SNAPSHOT.read_bytes())==m['original_row_xml_sha256']
 assert m['original_counts']=={'QabliFitch':138,'QabliExhaustiveDivision':56,'QabliDivisionConnector':112,'QabliDivisionBranchProof':112}
 assert len(m['text_slots'])==10 and len(m['new_masked_sha'])==6
 if 'pre_schema' in m:
  pre=m['pre_schema'];assert len(pre['new_masked_sha'])==6
  assert sha(PRE_SNAPSHOT.read_bytes())==pre['original_row_xml_sha256']
  assert pre['old_masked_sha']!=m['old_masked_sha']
  assert not set(pre['new_masked_sha'])&set(m['new_masked_sha'])
 return m
def stage_profile(root,m):
 t,i,rows=locate(root);digest=mask(rows[i])
 profiles=[('schema',m)]
 if 'pre_schema' in m:profiles.append(('pre_schema',m['pre_schema']))
 for stage,p in profiles:
  if digest in (p['old_masked_sha'],p['new_masked_sha'][0]):
   return {**m,**{k:p[k] for k in ('old_masked_sha','new_masked_sha','original_row_xml_sha256')},'stage':stage}
 raise ValueError(('unknown exact Qabli6 geometry',digest))
def text_state(root,m,side):
 wanted=m['text_slots'];seen=set()
 for p in root.iter(W+'p'):
  key=p.get(A)
  if key not in wanted:continue
  assert key not in seen;seen.add(key)
  ns=[n.text or '' for n in p.iter(W+'t')]
  if side=='old':assert ns==wanted[key]['native_slots'],(key,'old slots')
  else:
   assert [x for x in ns if x]==wanted[key]['new_slots'],(key,'new slots')
   assert [i for i,x in enumerate(ns) if x]==[i for i,x in enumerate(wanted[key]['native_slots']) if x],(key,'slot shape')
 assert seen==set(wanted)
def verify(root,m=None):
 m=m or stage_profile(root,load());text_state(root,m,'new')
 t,i,rows=locate(root);window=rows[i:i+6]
 assert [mask(x) for x in window]==m['new_masked_sha']
 assert [n.text for x in window for n in x.iter(W+'t') if n.text]==m['new_row_slots']
 assert anchors(rows[i+6])==[AFTER]
 assert [edges(c) for x in window for c in x.findall(W+'tc')]==[[],['right'],['right'],[]]*6
 c=counts(root)
 for k,n in m['original_counts'].items():assert c[k]==n
 return {'anchor':TRUNK,'stage':m.get('stage','schema'),'rows':6,'branch_anchors':list(IDS),'synthesis':AFTER,'counts':m['original_counts']}
def apply_geometry(root):
 m=stage_profile(root,load());text_state(root,m,'new');t,i,rows=locate(root)
 if mask(rows[i])==m['new_masked_sha'][0]:verify(root,m);return 0
 assert mask(rows[i])==m['old_masked_sha']
 forward(root,m);verify(root,m);return 1
def restore_for_replay(root):
 m=stage_profile(root,load());t,i,rows=locate(root)
 if mask(rows[i])==m['old_masked_sha']:
  assert anchors(rows[i+1])==[AFTER]
  actual=[n.text for n in rows[i].iter(W+'t') if n.text]
  if actual not in (m['old_row_slots'],m['new_row_slots']):
   # Fresh generation reaches this before intro-qabli-paragraphs.json
   # reapplies its earlier, exact §28 wording. One enumerated pre-schema
   # input only; leave it untouched for the prior ledger. The overlay and
   # inverse still require the regular reviewed slots.
   assert m['stage']=='pre_schema'
   early=m['pre_schema']['early_prior_ledger']
   assert early['anchor']=='28404650' and early['slot_index']==13
   assert len(early['row_slots'])==len(m['old_row_slots'])==14
   assert [j for j,(a,b) in enumerate(zip(early['row_slots'],m['old_row_slots'])) if a!=b]==[13]
   assert m['old_row_slots'][13]==m['new_row_slots'][13]
   assert actual==early['row_slots']
   pp=[p for p in rows[i].iter(W+'p') if p.get(A)==early['anchor']]
   assert len(pp)==1 and [n.text or '' for n in pp[0].iter(W+'t')]==early['native_slots']
   assert [x for x in early['native_slots'] if x]==[actual[13]]
   text_state(root,m,'old')
   c=counts(root)
   for k,n in m['original_counts'].items():assert c[k]==n
  return 0
 verify(root,m);inverse(root,m)
 assert mask(locate(root)[2][i])==m['old_masked_sha']
 return 1
