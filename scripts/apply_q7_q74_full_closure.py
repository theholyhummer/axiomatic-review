#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy, deepcopy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape, unescape
import hashlib, json, re, os

from apply_verified_edits import source_paragraphs

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'source/r2.docx'
REVIEWED=ROOT/'edits/r2-reviewed.docx'
LEDGER=ROOT/'edits/approved.json'
MANIFEST=ROOT/'review/q7-q74-full-closure.json'
REPORT=ROOT/'review/q7-q74-full-closure-verification.json'
OPEN=ROOT/'review/open-issues.md'
ACCEPTED=ROOT/'review/accepted-edits.md'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'

def vals(xml,p):
    return [unescape(xml[a:b].decode('utf-8')) for a,b in p.runs]
def ptext(xml,p):
    return ''.join(vals(xml,p))
def xmltext(p):
    return ''.join(t.text or '' for t in p.iter(W+'t'))

assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
records=json.loads(MANIFEST.read_text(encoding='utf-8'))['records']
ids={r['para_id'] for r in records}
assert len(ids)==len(records)
ledger=json.loads(LEDGER.read_text(encoding='utf-8'))
by={e['para_id']:deepcopy(e) for e in ledger}

with ZipFile(SOURCE) as z: source=z.read(DOC)
with ZipFile(REVIEWED) as z: current=z.read(DOC)
sp=source_paragraphs(source,ids)
cp=source_paragraphs(current,ids)
assert sp.keys()==ids and cp.keys()==ids

root=ET.fromstring(current)
before={p.get(W14+'paraId'):ET.tostring(p) for p in root.iter(W+'p') if p.get(W14+'paraId')}
changes=[]; changed=[]; audit=[]
for r in records:
    pid=r['para_id']; target=r['new_text']
    assert r['locator']==f"document:{sp[pid].ordinal:05d}",(pid,r['locator'],sp[pid].ordinal)
    node=next(p for p in root.iter(W+'p') if p.get(W14+'paraId')==pid)
    assert not list(node.iter(M+'oMath')),pid
    assert not list(node.iter(W+'fldChar')),pid
    cur=ptext(current,cp[pid])
    if cur!=target:
        cv=vals(current,cp[pid]); nz=[i for i,x in enumerate(cv) if x]; assert nz,pid
        first=nz[0]
        for i,(a,b) in enumerate(cp[pid].runs):
            new=escape(target if i==first else '').encode('utf-8')
            if current[a:b]!=new: changes.append((a,b,new))
        changed.append(pid)
    sv=vals(source,sp[pid]); nz=[i for i,x in enumerate(sv) if x]; assert nz,pid
    first=nz[0]
    runs=[{'run':i+1,'old':x,'new':target if i==first else ''}
          for i,x in enumerate(sv) if x and x!=(target if i==first else '')]
    entry=deepcopy(by.get(pid,{}))
    entry.update({
      'locator':r['locator'],'para_id':pid,'status':'approved','kind':'proof_revision',
      'runs':runs,
      'evidence':list(dict.fromkeys([*(entry.get('evidence') or []),r['locator'],
        'formal/Q7Q74FullClosure.lean','formal/Q74TotalAwarenessBridge.lean','review/q7-q74-full-closure.md',
        'formal/Q5Q23InternalClosure.lean'])),
      'inference_effect':'اغلاق ق7 وق7.4 وق7.5 وق7.6 على المنطوق الاصلي بجسر الوعي الكلي وشهادة تمام القيام',
      'dependent_review':'review/q7-q74-full-closure.md',
      'formatting_policy':'regular-proof-prose-v1'})
    by[pid]=entry
    audit.append({'locator':r['locator'],'para_id':pid,'old':cur,'new':target})

out=current
for a,b,new in sorted(changes,key=lambda x:x[0],reverse=True):
    out=out[:a]+new+out[b:]
rr=ET.fromstring(out)
after={p.get(W14+'paraId'):ET.tostring(p) for p in rr.iter(W+'p') if p.get(W14+'paraId')}
assert list(before)==list(after)
changed_set=set(changed)
assert all(before[k]==after[k] for k in before if k not in changed_set)
texts={p.get(W14+'paraId'):xmltext(p) for p in rr.iter(W+'p') if p.get(W14+'paraId')}
assert all(texts[r['para_id']]==r['new_text'] for r in records)
for tag in (M+'oMath',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
    assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)],tag

newledger=[]; seen=set()
for e in ledger:
    pid=e['para_id']; newledger.append(by[pid]); seen.add(pid)
for pid in ids-seen:newledger.append(by[pid])

if changes:
    tmp=REVIEWED.with_suffix('.q7q74.tmp')
    with ZipFile(REVIEWED) as zin,ZipFile(tmp,'w') as zout:
        zout.comment=zin.comment
        for item in zin.infolist():
            zout.writestr(copy(item),out if item.filename==DOC else zin.read(item.filename))
    with ZipFile(REVIEWED) as a,ZipFile(tmp) as b:
        assert b.testzip() is None and a.namelist()==b.namelist()
        assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
    os.replace(tmp,REVIEWED)

LEDGER.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')

open_text=OPEN.read_text(encoding='utf-8')
lines=open_text.splitlines()
removed=[x for x in lines if x.startswith('| ق٧٫٤ |') or x.startswith('| ق٧ وق٧٫٥ وق٧٫٦ |')]
assert len(removed) in (0,2),removed
OPEN.write_text('\n'.join(x for x in lines if x not in removed)+'\n',encoding='utf-8')

accepted=ACCEPTED.read_text(encoding='utf-8')
note='\n\n## اغلاق ق7 وق7.4 وق7.5 وق7.6\n\nاغلق ق7.4 بدورة القوام بين المعيار وفعل الحكم والوعي الكلي واغلق استخراج الجوهر الحامل في ق7.5 وق7.6 بشهادة تمام القيام المنجزة التي تستخرج اصلا بحسب ق5 مع حفظ المنطوق الاصلي وعدم استعمال منع كل تسلسل مطلق [التقرير](q7-q74-full-closure.md)\n'
if '## اغلاق ق7 وق7.4 وق7.5 وق7.6' not in accepted:
    ACCEPTED.write_text(accepted.rstrip()+note,encoding='utf-8')

REPORT.write_text(json.dumps({
 'records':len(records),'changed':len(changed),'changed_ids':changed,
 'removed_open_rows':removed,'paragraphs':audit
},ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print('Verified Q7/Q7.4 full closure:',len(records),'records;',len(changed),'changed')
