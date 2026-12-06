#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy,deepcopy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape,unescape
import hashlib,json,os
from apply_verified_edits import source_paragraphs
ROOT=Path(__file__).resolve().parents[1];SOURCE=ROOT/'source/r2.docx';REVIEWED=ROOT/'edits/r2-reviewed.docx';LEDGER=ROOT/'edits/approved.json';MANIFEST=ROOT/'review/connection-fourteen-motion-thirty-four-closure.json';OPEN=ROOT/'review/open-issues.md';ACCEPTED=ROOT/'review/accepted-edits.md';REPORT=ROOT/'review/connection-fourteen-motion-thirty-four-closure-verification.json';DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02';DOC='word/document.xml';W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';W14='{http://schemas.microsoft.com/office/word/2010/wordml}';M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
def vals(x,p):return [unescape(x[a:b].decode()) for a,b in p.runs]
def textp(x,p):return ''.join(vals(x,p))
def xt(p):return ''.join(t.text or '' for t in p.iter(W+'t'))
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
manifest=json.loads(MANIFEST.read_text());records=manifest['records'];ids={r['para_id'] for r in records}
with ZipFile(SOURCE) as z:source=z.read(DOC)
with ZipFile(REVIEWED) as z:current=z.read(DOC)
sp=source_paragraphs(source,ids);cp=source_paragraphs(current,ids);assert sp.keys()==ids and cp.keys()==ids
for r in records:r['locator']=f"document:{sp[r['para_id']].ordinal:05d}"
manifest['records']=records;MANIFEST.write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+'\n')
root=ET.fromstring(current);before={p.get(W14+'paraId'):ET.tostring(p) for p in root.iter(W+'p') if p.get(W14+'paraId')}
ledger=json.loads(LEDGER.read_text());by={e['para_id']:deepcopy(e) for e in ledger};changes=[];changed=[];audit=[]
for r in records:
 pid=r['para_id'];target=r['new_text'];node=next(p for p in root.iter(W+'p') if p.get(W14+'paraId')==pid);assert not list(node.iter(M+'oMath')) and not list(node.iter(W+'fldChar'))
 cur=textp(current,cp[pid]);cv=vals(current,cp[pid]);nz=[i for i,x in enumerate(cv) if x];assert nz;first=nz[0]
 if cur!=target:
  for i,(a,b) in enumerate(cp[pid].runs):
   new=escape(target if i==first else '').encode()
   if current[a:b]!=new:changes.append((a,b,new))
  changed.append(pid)
 sv=vals(source,sp[pid]);sn=[i for i,x in enumerate(sv) if x];assert sn;sf=sn[0]
 runs=[{'run':i+1,'old':x,'new':target if i==sf else ''} for i,x in enumerate(sv) if x and x!=(target if i==sf else '')]
 e=deepcopy(by.get(pid,{}));e.update({'locator':r['locator'],'para_id':pid,'status':'approved','kind':'proof_revision','runs':runs,'evidence':list(dict.fromkeys([*(e.get('evidence') or []),r['locator'],'formal/ConnectionFourteenMotionAndThirtyFourClosure.lean','review/connection-fourteen-motion-thirty-four-closure.md'])),'inference_effect':'فصل نواة الحركة في الوصل 14 عن السببية واغلاق الوصل 34 على هذه النواة','dependent_review':'review/connection-fourteen-motion-thirty-four-closure.md','formatting_policy':'regular-proof-prose-v1'});by[pid]=e;audit.append({'locator':r['locator'],'para_id':pid,'old':cur,'new':target})
out=current
for a,b,n in sorted(changes,key=lambda x:x[0],reverse=True):out=out[:a]+n+out[b:]
rr=ET.fromstring(out);after={p.get(W14+'paraId'):ET.tostring(p) for p in rr.iter(W+'p') if p.get(W14+'paraId')};assert list(before)==list(after);cs=set(changed);assert all(before[k]==after[k] for k in before if k not in cs);texts={p.get(W14+'paraId'):xt(p) for p in rr.iter(W+'p') if p.get(W14+'paraId')};assert all(texts[r['para_id']]==r['new_text'] for r in records)
for tag in (M+'oMath',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)]
new=[];seen=set()
for e in ledger:new.append(by[e['para_id']]);seen.add(e['para_id'])
for pid in ids-seen:new.append(by[pid])
if changes:
 tmp=REVIEWED.with_suffix('.w14m34.tmp')
 with ZipFile(REVIEWED) as zin,ZipFile(tmp,'w') as zout:
  zout.comment=zin.comment
  for item in zin.infolist():zout.writestr(copy(item),out if item.filename==DOC else zin.read(item.filename))
 with ZipFile(REVIEWED) as a,ZipFile(tmp) as b:
  assert b.testzip() is None and a.namelist()==b.namelist();assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
 os.replace(tmp,REVIEWED)
LEDGER.write_text(json.dumps(new,ensure_ascii=False,indent=2)+'\n')
lines=OPEN.read_text().splitlines();removed=[x for x in lines if x.startswith('| الوصل 34 |')];assert len(removed)==1,removed
newlines=[];updated14=False
for line in lines:
 if line in removed:continue
 if line.startswith('| الوصل 14 |'):
  cols=line.split('|');cols[5]=' **مفتوح في فرع السببية فقط بعد اغلاق نواة الحركة**: ثبتت فعلية التجدد الاعم واتصال السيلان ونفي الانات المستقلة ونفي كون السيلان عرضا ثانيا على موضوع قار من الوصلين 17 و18 ومن نواة الحركة المصححة بقيت الدعوى الكلية التي تنفي احتياج المتحقق الى خالق او علة وجودية او مغاير خارجي وشاهد `a_distinct_actual_ground_need_not_precede_itself` ما زال يبين ان المغاير المحدود لا يرد بمجرد اللاتعاكسية [نواة الحركة](connection-fourteen-motion-thirty-four-closure.md) [التحقيق](connection-fourteen.md) ';line='|'.join(cols);updated14=True
 newlines.append(line)
assert updated14;OPEN.write_text('\n'.join(newlines)+'\n')
acc=ACCEPTED.read_text()
if '## اغلاق نواة حركة الوصل 14 والوصل 34' not in acc:ACCEPTED.write_text(acc.rstrip()+'\n\n## اغلاق نواة حركة الوصل 14 والوصل 34\n\nفصلت نواة الحركة عن فرع السببية واصلحت فعلية التجدد والانات والموضوع القار بالوصول 17 و18 ثم ردت جميع تبعيات الوصل 34 الى هذه النواة فاغلق 34 وبقي من 14 فرع نفي العلة فقط [التقرير](connection-fourteen-motion-thirty-four-closure.md)\n')
REPORT.write_text(json.dumps({'records':len(records),'changed':len(changed),'removed':removed,'updated_w14':updated14,'paragraphs':audit},ensure_ascii=False,indent=2)+'\n')
print('Verified W14 motion core and W34 closure',len(records),len(changed))
