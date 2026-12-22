"""Independent page-safe Qabli6 §14–18 branch span. Strict anchor and native slots."""
from lxml import etree as E
from copy import deepcopy
from collections import Counter
from pathlib import Path
import json,hashlib
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
IDS=('1F776A16','432DA25D','48BA917E','386C6218','30FC0BF6')
TRUNK='5EC750E6';AFTER='50639CA8'
F=Path(__file__).resolve().parent
REVIEW=F if (F/'reviewed-qabli6-row12.json').exists() else F.parent/'review'
MANIFEST=REVIEW/'reviewed-qabli6-row12.json'
SNAPSHOT=REVIEW/'qabli6-row12-old.xml';PRE_SNAPSHOT=REVIEW/'qabli6-row12-old-pre-schema.xml'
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
def digest(x):return sha(E.tostring(x,method='c14n',exclusive=True))
def slots(x):return [n.text for n in x.iter(W+'t') if n.text]
def counts(r):return Counter(cap(t) for t in r.iter(W+'tbl'))
def locate(r,key=TRUNK):
 pp=[x for x in r.iter(W+'p') if x.get(A)==key];assert len(pp)==1
 tr=next(pp[0].iterancestors(W+'tr'));t=tr.getparent();assert cap(t)=='QabliFitch'
 rows=t.findall(W+'tr');i=rows.index(tr)+1
 assert anchors(rows[i-1])==[key]
 return t,i,rows
def setcap(t,c):t.find(W+'tblPr/'+W+'tblCaption').set(W+'val',c)
def cant(tr):
 pr=tr.find(W+'trPr')
 if pr is None:pr=E.Element(W+'trPr');tr.insert(0,pr)
 if pr.find(W+'cantSplit') is None:E.SubElement(pr,W+'cantSplit')
def rebuild(old):
 assert anchors(old)==list(IDS)
 orig=slots(old)
 assert [edges(c) for c in old.findall(W+'tc')]==[[],['right'],['right'],[]]
 host=old.findall(W+'tc')[-1]; h,div,merge=host.findall(W+'tbl');assert [cap(t) for t in (h,div,merge)]==['QabliDivisionConnector','QabliExhaustiveDivision','QabliDivisionConnector']
 row=div.find(W+'tr');rc,lc=row.findall(W+'tc')
 rp=rc.find(W+'tbl');lp=lc.find(W+'tbl')
 assert cap(rp)==cap(lp)=='QabliDivisionBranchProof'
 assert anchors(rp)==list(IDS[:1]) and anchors(lp)==list(IDS[1:])
 assert len(lp.findall(W+'tr'))==4
 out=[]
 for k in range(4):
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
  if k!=3:nc.remove(cm)
  assert [edges(c) for c in new.findall(W+'tc')]==[[],['right'],['right'],[]]
  assert anchors(new)==([IDS[0],IDS[1]] if k==0 else [IDS[k+1]])
  out.append(new)
 assert orig==[n for x in out for n in slots(x)]
 return out
def load():
 m=json.loads(MANIFEST.read_text())
 assert m['branch_anchors']==list(IDS) and m['trunk_anchor']==TRUNK and m['synthesis_anchor']==AFTER
 assert m['counts']=={'QabliFitch':138,'QabliExhaustiveDivision':56,'QabliDivisionConnector':112,'QabliDivisionBranchProof':112}
 assert sha(SNAPSHOT.read_bytes())==m['snapshot_sha256']
 assert len(m['new_masked_sha'])==4 and len(m['preserved_row16_hashes'])==6
 assert len(m['early_row_slots'])==len(m['row_slots'])
 assert [i for i,(a,b) in enumerate(zip(m['early_row_slots'],m['row_slots'])) if a!=b]==[9]
 if 'pre_schema' in m:
  p=m['pre_schema'];assert sha(PRE_SNAPSHOT.read_bytes())==p['snapshot_sha256']
  assert p['old_masked_sha']!=m['old_masked_sha'] and not set(p['new_masked_sha'])&set(m['new_masked_sha'])
 return m
def stage(root,m):
 t,i,rows=locate(root);d=mask(rows[i]);profiles=[('schema',m)]
 if 'pre_schema' in m:profiles.append(('pre_schema',m['pre_schema']))
 for name,p in profiles:
  if d in (p['old_masked_sha'],p['new_masked_sha'][0]):
   return {**m,**{k:p[k] for k in ('old_masked_sha','new_masked_sha','snapshot_sha256','preserved_row16_hashes')},'stage':name}
 raise ValueError(('unknown exact Qabli6 row12 geometry',d))
def protect(root,m):
 t,i,r=locate(root,'2863B0C6')
 assert [digest(x) for x in r[i:i+6]]==m['preserved_row16_hashes']
 assert anchors(r[i+6])==['44D63085']
 c=counts(root)
 for k,n in m['counts'].items():assert c[k]==n
def verify(root,m=None):
 m=m or stage(root,load());protect(root,m)
 t,i,rows=locate(root);win=rows[i:i+4]
 assert [mask(x) for x in win]==m['new_masked_sha']
 assert [n for x in win for n in slots(x)]==m['row_slots']
 assert anchors(rows[i+4])==[AFTER]
 assert [edges(c) for x in win for c in x.findall(W+'tc')]==[[],['right'],['right'],[]]*4
 return {'anchor':TRUNK,'stage':m['stage'],'rows':4,'counts':m['counts'],'preserved_row16':True}
def apply_geometry(root):
 m=stage(root,load());protect(root,m)
 t,i,rows=locate(root)
 if mask(rows[i])==m['new_masked_sha'][0]:verify(root,m);return 0
 old=rows[i];assert mask(old)==m['old_masked_sha'] and slots(old)==m['row_slots']
 assert anchors(rows[i+1])==[AFTER]
 new=rebuild(old);assert [mask(x) for x in new]==m['new_masked_sha']
 pos=t.index(old);t.remove(old)
 for j,x in enumerate(new):t.insert(pos+j,x)
 verify(root,m);return 1
def restore_for_replay(root):
 m=stage(root,load());t,i,rows=locate(root)
 if mask(rows[i])==m['old_masked_sha']:
  assert anchors(rows[i+1])==[AFTER]
  # The earlier publisher may supply both old carriers, before the row16
  # overlay. Accept only the exact stage and old row16 geometry; exact 10-slot
  # state identifies the matching §18 text. A partly edited state is rejected.
  import reviewed_qabli6_page_rows as earlier
  q=earlier.stage_profile(root,earlier.load())
  assert q['stage']==m['stage']
  t16,j,r16=earlier.locate(root)
  if earlier.mask(r16[j])==q['old_masked_sha']:
   assert earlier.restore_for_replay(root)==0
   c=counts(root)
   for k,n in m['counts'].items():assert c[k]==n
   try:earlier.text_state(root,q,'old')
   except AssertionError:
    earlier.text_state(root,q,'new');assert slots(rows[i])==m['row_slots']
   else:assert slots(rows[i])==m['early_row_slots']
   return 0
  protect(root,m)
  assert slots(rows[i])==m['row_slots']
  return 0
 protect(root,m)
 verify(root,m);win=rows[i:i+4];old=E.fromstring((PRE_SNAPSHOT if m['stage']=='pre_schema' else SNAPSHOT).read_bytes())
 assert mask(old)==m['old_masked_sha'] and slots(old)==m['row_slots']
 pos=t.index(win[0])
 for x in win:t.remove(x)
 t.insert(pos,old);protect(root,m)
 return 1
def serial(r):return E.tostring(r,encoding='UTF-8',xml_declaration=True,standalone=True)
