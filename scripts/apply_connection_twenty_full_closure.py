#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy,deepcopy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape,unescape
import hashlib,json,os
from apply_verified_edits import source_paragraphs
ROOT=Path(__file__).resolve().parents[1];SOURCE=ROOT/'source/r2.docx';REVIEWED=ROOT/'edits/r2-reviewed.docx';LEDGER=ROOT/'edits/approved.json';MANIFEST=ROOT/'review/connection-twenty-full-closure.json';OPEN=ROOT/'review/open-issues.md';ACCEPTED=ROOT/'review/accepted-edits.md';REPORT=ROOT/'review/connection-twenty-full-closure-verification.json';DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02';DOC='word/document.xml';W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';W14='{http://schemas.microsoft.com/office/word/2010/wordml}';M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
def vals(x,p):return [unescape(x[a:b].decode()) for a,b in p.runs]
def textp(x,p):return ''.join(vals(x,p))
def xt(p):return ''.join(t.text or '' for t in p.iter(W+'t'))
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
manifest=json.loads(MANIFEST.read_text())
records=manifest['records'];ids={r['para_id'] for r in records}
with ZipFile(SOURCE) as z:source=z.read(DOC)
with ZipFile(REVIEWED) as z:current=z.read(DOC)
sp=source_paragraphs(source,ids);cp=source_paragraphs(current,ids);assert sp.keys()==ids and cp.keys()==ids
# ParaId is the stable identity. Canonicalize every human locator from the
# immutable source document before any edit, so stale display ordinals cannot
# redirect a patch or abort a semantically correct repair.
for r in records:
    r['locator']=f"document:{sp[r['para_id']].ordinal:05d}"
manifest['records']=records
MANIFEST.write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+'\n')
root=ET.fromstring(current);before={p.get(W14+'paraId'):ET.tostring(p) for p in root.iter(W+'p') if p.get(W14+'paraId')}
ledger=json.loads(LEDGER.read_text());by={e['para_id']:deepcopy(e) for e in ledger};changes=[];changed=[];audit=[]
for r in records:
 pid=r['para_id'];target=r['new_text']
 node=next(p for p in root.iter(W+'p') if p.get(W14+'paraId')==pid);assert not list(node.iter(M+'oMath')) and not list(node.iter(W+'fldChar'))
 cur=textp(current,cp[pid]);cv=vals(current,cp[pid]);nz=[i for i,x in enumerate(cv) if x];assert nz;first=nz[0]
 if cur!=target:
  for i,(a,b) in enumerate(cp[pid].runs):
   new=escape(target if i==first else '').encode()
   if current[a:b]!=new:changes.append((a,b,new))
  changed.append(pid)
 sv=vals(source,sp[pid]);sn=[i for i,x in enumerate(sv) if x];assert sn;sf=sn[0]
 runs=[{'run':i+1,'old':x,'new':target if i==sf else ''} for i,x in enumerate(sv) if x and x!=(target if i==sf else '')]
 e=deepcopy(by.get(pid,{}));e.update({'locator':r['locator'],'para_id':pid,'status':'approved','kind':'proof_revision','runs':runs,'evidence':list(dict.fromkeys([*(e.get('evidence') or []),r['locator'],'formal/ConnectionTwentyFullClosure.lean','review/connection-twenty-full-closure.md'])),'inference_effect':'اغلاق الوصل 20 باستقلال قانون القبول عن هوية الفاعل مع حفظ اختلاف العلاقات','dependent_review':'review/connection-twenty-full-closure.md','formatting_policy':'regular-proof-prose-v1'});by[pid]=e;audit.append({'locator':r['locator'],'para_id':pid,'old':cur,'new':target})
out=current
for a,b,n in sorted(changes,key=lambda x:x[0],reverse=True):out=out[:a]+n+out[b:]
rr=ET.fromstring(out);after={p.get(W14+'paraId'):ET.tostring(p) for p in rr.iter(W+'p') if p.get(W14+'paraId')};assert list(before)==list(after);cs=set(changed);assert all(before[k]==after[k] for k in before if k not in cs);texts={p.get(W14+'paraId'):xt(p) for p in rr.iter(W+'p') if p.get(W14+'paraId')};assert all(texts[r['para_id']]==r['new_text'] for r in records)
for tag in (M+'oMath',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)]
new=[];seen=set()
for e in ledger:new.append(by[e['para_id']]);seen.add(e['para_id'])
for pid in ids-seen:new.append(by[pid])
if changes:
 tmp=REVIEWED.with_suffix('.w20.tmp')
 with ZipFile(REVIEWED) as zin,ZipFile(tmp,'w') as zout:
  zout.comment=zin.comment
  for item in zin.infolist():zout.writestr(copy(item),out if item.filename==DOC else zin.read(item.filename))
 with ZipFile(REVIEWED) as a,ZipFile(tmp) as b:
  assert b.testzip() is None and a.namelist()==b.namelist();assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
 os.replace(tmp,REVIEWED)
LEDGER.write_text(json.dumps(new,ensure_ascii=False,indent=2)+'\n')
lines=OPEN.read_text().splitlines();removed=[x for x in lines if x.startswith('| الوصل 20 |')];assert len(removed)==1
OPEN.write_text('\n'.join(x for x in lines if x not in removed)+'\n')
acc=ACCEPTED.read_text()
if '## اغلاق الوصل 20' not in acc:ACCEPTED.write_text(acc.rstrip()+'\n\n## اغلاق الوصل 20\n\nاغلق قانون القبول باستقلاله عن هوية الفاعل مع السماح بثبوت الفاعل في علاقة اخرى من غير استعمال دور بين جهتين [التقرير](connection-twenty-full-closure.md)\n')
REPORT.write_text(json.dumps({'records':len(records),'changed':len(changed),'removed':removed,'paragraphs':audit},ensure_ascii=False,indent=2)+'\n')
print('Verified W20 full closure',len(records),len(changed))
