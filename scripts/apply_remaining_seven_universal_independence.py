#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy,deepcopy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape,unescape
import hashlib,json,re
from apply_verified_edits import source_paragraphs,apply_edits
ROOT=Path(__file__).resolve().parents[1];SOURCE=ROOT/'source/r2.docx';REVIEWED=ROOT/'edits/r2-reviewed.docx';LEDGER=ROOT/'edits/approved.json'
MANIFEST=ROOT/'review/remaining-seven-universal-independence.json';REPORT=ROOT/'review/remaining-seven-universal-independence-verification.json'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02';DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';W14='{http://schemas.microsoft.com/office/word/2010/wordml}';M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
def vals(xml,p):return [unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]
def ptext(xml,p):return ''.join(vals(xml,p))
def norm(s):return re.sub(r'\s+','',s)
def desired_values(source_values,target,toc=False):
 nz=[i for i,x in enumerate(source_values) if x];assert nz
 out=list(source_values);first=nz[0];out[first]=target
 for i in nz[1:]:
  if not toc or not re.fullmatch(r'\d+',source_values[i].strip()):out[i]=''
 return out
def patch(path=REVIEWED):
 path=Path(path);assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
 rec=json.loads(MANIFEST.read_text(encoding='utf-8'))['records'];ids={r['para_id'] for r in rec}
 ledger=json.loads(LEDGER.read_text(encoding='utf-8'));by={e['para_id']:deepcopy(e) for e in ledger}
 with ZipFile(SOURCE) as z:source=z.read(DOC)
 with ZipFile(path) as z:current=z.read(DOC)
 lv=apply_edits(source,ledger);sp=source_paragraphs(source,ids);cp=source_paragraphs(current,ids);lp=source_paragraphs(lv,ids)
 root=ET.fromstring(current);before={p.get(W14+'paraId'):ET.tostring(p) for p in root.iter(W+'p') if p.get(W14+'paraId')}
 changes=[];changed=[];audit=[]
 for r in rec:
  pid=r['para_id'];target=r['new_text'];assert r['locator']==f"document:{sp[pid].ordinal:05d}",pid
  node=next(p for p in root.iter(W+'p') if p.get(W14+'paraId')==pid);assert not list(node.iter(M+'oMath')),pid
  cur=ptext(current,cp[pid]);expected=ptext(lv,lp[pid])
  assert norm(cur)==norm(expected),(pid,'current target differs from approved ledger',cur,expected)
  sv=vals(source,sp[pid]);cv=vals(current,cp[pid]);assert len(sv)==len(cv),(pid,'run-count drift')
  desired=desired_values(sv,target,bool(r.get('toc_title')))
  if cv!=desired:
   for i,(a,b) in enumerate(cp[pid].runs):
    new=escape(desired[i]).encode('utf-8')
    if current[a:b]!=new:changes.append((a,b,new))
   changed.append(pid)
  runs=[{'run':i+1,'old':x,'new':desired[i]} for i,x in enumerate(sv) if x!=desired[i]]
  e=by.get(pid,{})
  e.update({'locator':r['locator'],'para_id':pid,'status':'approved','kind':'universal_claim_restoration','runs':runs,
   'evidence':list(dict.fromkeys([*(e.get('evidence') or []),r['locator'],'formal/RemainingSevenUniversalIndependence.lean','review/remaining-seven-universal-independence-final.md'])),
   'inference_effect':'استعادة منطوق الوصل 10 الكلي مع ابقاء تشخيص استقلال جسره في سجل التحقيق',
   'dependent_review':'review/remaining-seven-universal-independence-final.md','formatting_policy':'heading3-original-claim-v1'})
  by[pid]=e;audit.append({'locator':r['locator'],'para_id':pid,'old':cur,'new':target})
 out=current
 for a,b,new in sorted(changes,key=lambda x:x[0],reverse=True):out=out[:a]+new+out[b:]
 rr=ET.fromstring(out);after={p.get(W14+'paraId'):ET.tostring(p) for p in rr.iter(W+'p') if p.get(W14+'paraId')}
 assert list(before)==list(after);cs=set(changed);assert all(before[k]==after[k] for k in before if k not in cs)
 texts={p.get(W14+'paraId'):''.join(t.text or '' for t in p.iter(W+'t')) for p in rr.iter(W+'p') if p.get(W14+'paraId')}
 for r in rec:
  txt=texts[r['para_id']]
  if r.get('toc_title'):
   assert norm(txt).startswith(norm(r['new_text'])),(r['para_id'],txt)
   page=[x for x in vals(source,sp[r['para_id']]) if re.fullmatch(r'\d+',x.strip())]
   if page:assert page[-1] in txt,(r['para_id'],'TOC page result lost',page[-1],txt)
  else:
   assert txt==r['new_text'],(r['para_id'],txt,r['new_text'])
 for tag in (M+'oMath',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
  assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)],tag
 newledger=[];seen=set()
 for e in ledger:
  pid=e['para_id'];newledger.append(by[pid]);seen.add(pid)
 for pid in ids-seen:newledger.append(by[pid])
 if changes:
  tmp=path.with_suffix('.remaining7.tmp')
  with ZipFile(path) as zin,ZipFile(tmp,'w') as zout:
   zout.comment=zin.comment
   for item in zin.infolist():zout.writestr(copy(item),out if item.filename==DOC else zin.read(item.filename))
  with ZipFile(path) as a,ZipFile(tmp) as b:
   assert b.testzip() is None and a.namelist()==b.namelist()
   assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
  tmp.replace(path)
 LEDGER.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
 REPORT.write_text(json.dumps({'records':len(rec),'changed':len(changed),'changed_ids':changed,'paragraphs':audit},ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
 print('Verified remaining seven universal audit:',len(rec),'records;',len(changed),'changed')
if __name__=='__main__':patch()
