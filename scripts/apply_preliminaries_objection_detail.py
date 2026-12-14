#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy, deepcopy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape, unescape
import hashlib, json
from apply_verified_edits import source_paragraphs, apply_edits
from apply_explanatory_sections import pars, plain, splice, DOC, W
from polish_preliminary_prose import equivalent
ROOT=Path(__file__).resolve().parents[1];SOURCE=ROOT/'source/r2.docx';REVIEWED=ROOT/'edits/r2-reviewed.docx'
LEDGER=ROOT/'edits/approved.json';MANIFEST=ROOT/'review/preliminaries-objection-detail.json'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02';M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
def vals(xml,p):return [unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]
def paragraph_text(xml,p):return ''.join(vals(xml,p))
def patch(path=REVIEWED):
 path=Path(path);assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
 data=json.loads(MANIFEST.read_text(encoding='utf-8'))['records'];ids={r['para_id'] for r in data};assert len(ids)==len(data)
 ledger=json.loads(LEDGER.read_text(encoding='utf-8'));by={e['para_id']:deepcopy(e) for e in ledger}
 with ZipFile(SOURCE) as z:source=z.read(DOC)
 with ZipFile(path) as z:current=z.read(DOC)
 sp=source_paragraphs(source,ids);cp=source_paragraphs(current,ids);assert sp.keys()==ids and cp.keys()==ids
 lv=apply_edits(source,ledger);lp=source_paragraphs(lv,ids);root,prior=pars(current);changes=[];changed=[];audit=[]
 for r in data:
  pid=r['para_id'];target=r['new_text'];assert r['locator']==f"document:{sp[pid].ordinal:05d}"
  node=prior[pid]
  for tag in (M+'oMath',W+'fldChar',W+'instrText',W+'footnoteReference'):assert not list(node.iter(tag)),(pid,tag)
  cur=paragraph_text(current,cp[pid]);expected=paragraph_text(lv,lp[pid])
  if cur!=target:
   assert equivalent(cur,expected) or cur in r.get('prior_deployed_texts',[]),(pid,'unexpected current text',cur,r.get('prior_deployed_texts',[]))
   cv=vals(current,cp[pid]);nz=[i for i,x in enumerate(cv) if x];assert nz;first=nz[0]
   for i,(a,b) in enumerate(cp[pid].runs):
    new=escape(target if i==first else '').encode('utf-8')
    if current[a:b]!=new:changes.append((a,b,new))
   changed.append(pid)
  sv=vals(source,sp[pid]);sn=[i for i,x in enumerate(sv) if x];assert sn;first=sn[0]
  runs=[{'run':i+1,'old':x,'new':target if i==first else ''} for i,x in enumerate(sv) if x and x!=(target if i==first else '')]
  e=by.get(pid,{})
  e.update({'locator':r['locator'],'para_id':pid,'status':'approved','kind':'objection_reply','runs':runs,
   'evidence':list(dict.fromkeys([*(e.get('evidence') or []),*r.get('evidence',[]),'review/preliminaries-objection-detail.md'])),
   'inference_effect':r['effect'],'dependent_review':'review/preliminaries-objection-detail.md','formatting_policy':'regular-proof-prose-v1'})
  by[pid]=e;audit.append({'locator':r['locator'],'para_id':pid,'old':cur,'new':target})
 new=splice(current,changes);rr,ps=pars(new);assert list(prior)==list(ps);assert all(plain(ps[r['para_id']])==r['new_text'] for r in data)
 unchanged=set(prior)-set(changed);assert all(ET.tostring(prior[k])==ET.tostring(ps[k]) for k in unchanged)
 for tag in (M+'oMath',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
  assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)]
 out=[];seen=set()
 for e in ledger:pid=e['para_id'];out.append(by[pid]);seen.add(pid)
 for pid in ids-seen:out.append(by[pid])
 if changes:
  tmp=path.with_suffix('.prelim-objections.tmp')
  with ZipFile(path) as zin,ZipFile(tmp,'w') as zout:
   zout.comment=zin.comment
   for item in zin.infolist():zout.writestr(copy(item),new if item.filename==DOC else zin.read(item.filename))
  with ZipFile(path) as old,ZipFile(tmp) as z:
   assert z.testzip() is None and old.namelist()==z.namelist() and all(old.read(k)==z.read(k) for k in old.namelist() if k!=DOC)
  tmp.replace(path)
 LEDGER.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
 (ROOT/'review/preliminaries-objection-detail-verification.json').write_text(json.dumps({'records':len(data),'changed':len(changed),'paragraphs':audit},ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
 print('Verified detailed preliminaries objections:',len(data),'records;',len(changed),'Word paragraphs changed.')
if __name__=='__main__':patch()
