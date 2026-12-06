#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy,deepcopy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape,unescape
import hashlib,json,re
from apply_verified_edits import source_paragraphs,apply_edits
ROOT=Path(__file__).resolve().parents[1];SOURCE=ROOT/'source/r2.docx';REVIEWED=ROOT/'edits/r2-reviewed.docx';LEDGER=ROOT/'edits/approved.json'
MANIFEST=ROOT/'review/connections-twenty-two-and-twenty-four-closure.json';VERIFY=ROOT/'review/connections-twenty-two-and-twenty-four-closure-verification.json'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02';DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';W14='{http://schemas.microsoft.com/office/word/2010/wordml}';M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
def vals(xml,p):return [unescape(xml[a:b].decode()) for a,b in p.runs]
def ptext(xml,p):return ''.join(vals(xml,p))
def norm(s):return re.sub(r'\s+','',s)
def reviews():
 p=ROOT/'review/open-issues.md';s=p.read_text();s='\n'.join(x for x in s.split('\n') if not re.match(r'^\| الوصل (22|24) \|',x));p.write_text(s)
 note='اغلق الوصل 22 على تعريف ت9 للتناهي بالفعل وتعريف ت12 للا تناهي بالنوع بوصفه عدم الوقوف عند نوع اخير مع بقاء القابلية لا بوصفه عددا لا متناهيا من اسماء الانواع واغلق الوصل 24 على شرطه الصريح بقدر ثبوت الحد والاستعداد النوعي بعد اغلاق بقاء حامل القابلية في الوصل 21'
 for rel in ['review/CONTINUATION.md','review/accepted-edits.md']:
  q=ROOT/rel;t=q.read_text()
  if note not in t:
   t=(note+'\n\n'+t) if rel.endswith('CONTINUATION.md') else (t.rstrip()+'\n\n## اغلاق الوصلين 22 و24\n\n'+note+'\n')
   q.write_text(t)
 q=ROOT/'review/connections-twenty-one-to-twenty-five-audit.md';t=q.read_text()
 if note not in t:q.write_text(t.rstrip()+'\n\n## اغلاق الوصلين 22 و24\n\n'+note+'\n')
def patch():
 assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
 rec=json.loads(MANIFEST.read_text())['records'];ids={r['para_id'] for r in rec};ledger=json.loads(LEDGER.read_text());by={e['para_id']:deepcopy(e) for e in ledger}
 with ZipFile(SOURCE) as z:source=z.read(DOC)
 with ZipFile(REVIEWED) as z:cur=z.read(DOC)
 view=apply_edits(source,ledger);sp=source_paragraphs(source,ids);cp=source_paragraphs(cur,ids);lp=source_paragraphs(view,ids);assert sp.keys()==ids and cp.keys()==ids and lp.keys()==ids
 root=ET.fromstring(cur);before={p.get(W14+'paraId'):ET.tostring(p) for p in root.iter(W+'p') if p.get(W14+'paraId')};changes=[];changed=[];audit=[]
 for r in rec:
  pid=r['para_id'];tar=r['new_text'];assert r['locator']==f"document:{sp[pid].ordinal:05d}";node=next(p for p in root.iter(W+'p') if p.get(W14+'paraId')==pid);assert not list(node.iter(M+'oMath'))
  old=ptext(cur,cp[pid]);exp=ptext(view,lp[pid])
  if old!=tar:
   assert norm(old)==norm(exp),(pid,old,exp);vv=vals(cur,cp[pid]);nz=[i for i,x in enumerate(vv) if x];assert nz;first=nz[0]
   for i,(a,b) in enumerate(cp[pid].runs):
    new=escape(tar if i==first else '').encode()
    if cur[a:b]!=new:changes.append((a,b,new))
   changed.append(pid)
  sv=vals(source,sp[pid]);nz=[i for i,x in enumerate(sv) if x];assert nz;first=nz[0]
  runs=[{'run':i+1,'old':x,'new':tar if i==first else ''} for i,x in enumerate(sv) if x and x!=(tar if i==first else '')]
  e=by.get(pid,{});e.update({'locator':r['locator'],'para_id':pid,'status':'approved','kind':'connections_22_24_closure','runs':runs,'evidence':list(dict.fromkeys([*(e.get('evidence') or []),r['locator'],'formal/ConnectionsTwentyTwoAndTwentyFourClosure.lean','review/connections-twenty-two-and-twenty-four-closure.md'])),'inference_effect':'اغلاق الوصل 22 على ت9 وت12 واغلاق الوصل 24 على شرط الحد والاستعداد النوعي','dependent_review':'review/connections-twenty-two-and-twenty-four-closure.md','formatting_policy':'regular-proof-prose-v1'});by[pid]=e;audit.append({'locator':r['locator'],'para_id':pid,'old':old,'new':tar})
 out=cur
 for a,b,new in sorted(changes,key=lambda x:x[0],reverse=True):out=out[:a]+new+out[b:]
 rr=ET.fromstring(out);after={p.get(W14+'paraId'):ET.tostring(p) for p in rr.iter(W+'p') if p.get(W14+'paraId')};assert list(before)==list(after);cs=set(changed);assert all(before[k]==after[k] for k in before if k not in cs)
 texts={p.get(W14+'paraId'):''.join(t.text or '' for t in p.iter(W+'t')) for p in rr.iter(W+'p') if p.get(W14+'paraId')};assert all(texts[r['para_id']]==r['new_text'] for r in rec)
 for tag in (M+'oMath',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)]
 nl=[];seen=set()
 for e in ledger:pid=e['para_id'];nl.append(by[pid]);seen.add(pid)
 for pid in ids-seen:nl.append(by[pid])
 if changes:
  tmp=REVIEWED.with_suffix('.w22w24.tmp')
  with ZipFile(REVIEWED) as zin,ZipFile(tmp,'w') as zout:
   zout.comment=zin.comment
   for item in zin.infolist():zout.writestr(copy(item),out if item.filename==DOC else zin.read(item.filename))
  with ZipFile(REVIEWED) as a,ZipFile(tmp) as b:assert b.testzip() is None and a.namelist()==b.namelist() and all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
  tmp.replace(REVIEWED)
 LEDGER.write_text(json.dumps(nl,ensure_ascii=False,indent=2)+'\n');reviews();VERIFY.write_text(json.dumps({'records':len(rec),'changed':len(changed),'changed_ids':changed,'paragraphs':audit},ensure_ascii=False,indent=2)+'\n')
 print('Verified W22 and W24 closure:',len(rec),'records;',len(changed),'changed')
if __name__=='__main__':patch()
