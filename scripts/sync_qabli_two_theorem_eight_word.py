#!/usr/bin/env python3
from copy import deepcopy, copy
from pathlib import Path
from zipfile import ZipFile
from xml.sax.saxutils import escape, unescape
import hashlib,json,os,re
from apply_verified_edits import source_paragraphs

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'source/r2.docx'; REVIEWED=ROOT/'edits/r2-reviewed.docx'
LEDGER=ROOT/'edits/approved.json'; CAND=ROOT/'review/preliminaries-two-theorem-eight-sync-candidates.json'
DOC='word/document.xml'; DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
cand=json.loads(CAND.read_text(encoding='utf-8')); ids={c['para_id'] for c in cand}
with ZipFile(SOURCE) as z: sx=z.read(DOC)
with ZipFile(REVIEWED) as z: cx=z.read(DOC)
sp=source_paragraphs(sx,ids); cp=source_paragraphs(cx,ids)
assert sp.keys()==ids and cp.keys()==ids
def dec(b): return unescape(b.decode('utf-8'))
def vals(xml,p): return [dec(xml[a:b]) for a,b in p.runs]
def plain(xml,p): return ''.join(vals(xml,p))
ledger=json.loads(LEDGER.read_text(encoding='utf-8')); by={e['para_id']:deepcopy(e) for e in ledger}
changes=[]
for c in cand:
    pid=c['para_id']; assert c['locator']==f"document:{sp[pid].ordinal:05d}",pid
    current=plain(cx,cp[pid]); assert current.strip(),pid
    sv=vals(sx,sp[pid]); nz=[i for i,x in enumerate(sv) if x]; assert nz,pid
    first=nz[0]
    runs=[{'run':i+1,'old':x,'new':c['new_text'] if i==first else ''} for i,x in enumerate(sv)
          if x and x!=(c['new_text'] if i==first else '')]
    entry=by.get(pid,{})
    entry.update({
      'locator':c['locator'],'para_id':pid,'status':'approved','kind':'proof_revision','runs':runs,
      'evidence':list(dict.fromkeys([*(entry.get('evidence') or []),
        'review/preliminaries-two-binding-closure.md',
        'formal/BookProofs.lean#WaslFasl.PreliminariesTwoBindingClosure.theorem_eight_for_binding_entitlements',
        'document:02610','document:02625','document:02629'])),
      'inference_effect':'استرداد عموم م٨ برد شرط الاستلزام الى معنى الالزام البرهاني نفسه ومزامنة جميع مواضع الدعوى',
      'dependent_review':'review/preliminaries-two-binding-closure.md',
      'formatting_policy':'regular-proof-prose-v1'})
    by[pid]=entry
    cv=vals(cx,cp[pid]); cnz=[i for i,x in enumerate(cv) if x]; assert cnz,pid
    for i,(a,b) in enumerate(cp[pid].runs):
        new=escape(c['new_text'] if i==cnz[0] else '').encode()
        if cx[a:b]!=new: changes.append((a,b,new))
newledger=[]; seen=set()
for e in ledger:
    pid=e['para_id']; newledger.append(by[pid]); seen.add(pid)
for pid in ids-seen:newledger.append(by[pid])
parts=[];end=0
for a,b,new in sorted(changes):
    assert a>=end; parts.extend((cx[end:a],new)); end=b
nx=b''.join([*parts,cx[end:]])
np=source_paragraphs(nx,ids)
for c in cand: assert plain(nx,np[c['para_id']])==c['new_text'],c['locator']
tmp=REVIEWED.with_suffix('.m8sync.tmp')
with ZipFile(REVIEWED) as zin,ZipFile(tmp,'w') as zout:
    zout.comment=zin.comment
    for m in zin.infolist():zout.writestr(copy(m),nx if m.filename==DOC else zin.read(m.filename))
with ZipFile(REVIEWED) as old,ZipFile(tmp) as new:
    assert new.testzip() is None and old.namelist()==new.namelist()
    assert all(old.read(n)==new.read(n) for n in old.namelist() if n!=DOC)
os.replace(tmp,REVIEWED)
LEDGER.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print('synced',len(cand),'paragraphs')
for c in cand:print(c['locator'],c['para_id'])
