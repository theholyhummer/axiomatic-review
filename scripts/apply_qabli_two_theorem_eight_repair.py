#!/usr/bin/env python3
from copy import deepcopy, copy
from pathlib import Path
from zipfile import ZipFile
from xml.sax.saxutils import escape, unescape
import hashlib, json, os, re

from apply_verified_edits import source_paragraphs, apply_edits

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'source/r2.docx'
REVIEWED=ROOT/'edits/r2-reviewed.docx'
LEDGER=ROOT/'edits/approved.json'
CANDIDATES=ROOT/'review/preliminaries-two-theorem-eight-word-candidates.json'
DOC='word/document.xml'
DIGEST='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'

assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
cand=json.loads(CANDIDATES.read_text(encoding='utf-8'))
ids={c['para_id'] for c in cand}
assert len(ids)==len(cand)

with ZipFile(SOURCE) as z: source_xml=z.read(DOC)
with ZipFile(REVIEWED) as z: current_xml=z.read(DOC)
source=source_paragraphs(source_xml,ids)
current=source_paragraphs(current_xml,ids)
assert source.keys()==ids and current.keys()==ids

def decode(raw): return unescape(raw.decode('utf-8'))
def norm(s): return re.sub(r'\s+','',s)
def run_values(xml,p):
    return [decode(xml[a:b]) for a,b in p.runs]
def plain(xml,p):
    return ''.join(run_values(xml,p))

ledger=json.loads(LEDGER.read_text(encoding='utf-8'))
by={e['para_id']:deepcopy(e) for e in ledger}
for c in cand:
    pid=c['para_id']
    sp=source[pid]; cp=current[pid]
    assert c['locator']==f"document:{sp.ordinal:05d}"
    assert norm(plain(source_xml,sp))==norm(c['source_text']), (pid,'source')
    assert norm(plain(current_xml,cp))==norm(c['expected_current']), (pid,'current')
    vals=run_values(source_xml,sp)
    nonempty=[i for i,x in enumerate(vals) if x]
    assert nonempty
    first=nonempty[0]
    runs=[{'run':i+1,'old':x,'new':c['new_text'] if i==first else ''}
          for i,x in enumerate(vals) if x and x!=(c['new_text'] if i==first else '')]
    entry=by.get(pid,{})
    old_evidence=entry.get('evidence') or []
    entry.update({
      'locator':c['locator'],'para_id':pid,'status':'approved','kind':'proof_revision',
      'runs':runs,
      'evidence':list(dict.fromkeys([*old_evidence,
        'review/preliminaries-two-theorem-eight-repair.md',
        'formal/QabliTwoFoundationRepair.lean',
        'review/preliminaries-four-transition-general-manuscript.md'])),
      'inference_effect':'تقييد المبرهنة ٨ بعين شرط الاستلزام الذي يستعمله برهانها وحذف التعميم المنقوض من مجرد الفعلية والاستعمال',
      'dependent_review':'review/preliminaries-two-theorem-eight-repair.md',
      'formatting_policy':'regular-proof-prose-v1'
    })
    by[pid]=entry

newledger=[]
seen=set()
for e in ledger:
    pid=e['para_id']
    newledger.append(by[pid]);seen.add(pid)
for pid in ids-seen:newledger.append(by[pid])

# Reproduction check from preserved source for the two repaired paragraphs.
rebuilt=apply_edits(source_xml,newledger)
rb=source_paragraphs(rebuilt,ids)
for c in cand:
    assert plain(rebuilt,rb[c['para_id']])==c['new_text'], c['locator']

# Patch only text runs of the two current paragraphs, preserving all other XML bytes.
changes=[]
for c in cand:
    p=current[c['para_id']]
    vals=run_values(current_xml,p)
    nz=[i for i,x in enumerate(vals) if x]
    assert nz
    first=nz[0]
    for i,(a,b) in enumerate(p.runs):
        old=current_xml[a:b]
        new=escape(c['new_text'] if i==first else '').encode('utf-8')
        if old!=new:changes.append((a,b,new))

parts=[];end=0
for a,b,new in sorted(changes):
    assert a>=end
    parts.extend((current_xml[end:a],new));end=b
newxml=b''.join([*parts,current_xml[end:]])
after=source_paragraphs(newxml,ids)
for c in cand:
    assert plain(newxml,after[c['para_id']])==c['new_text'],c['locator']

tmp=REVIEWED.with_suffix('.theorem8.tmp')
with ZipFile(REVIEWED) as zin,ZipFile(tmp,'w') as zout:
    zout.comment=zin.comment
    for member in zin.infolist():
        zout.writestr(copy(member),newxml if member.filename==DOC else zin.read(member))
with ZipFile(REVIEWED) as old,ZipFile(tmp) as new:
    assert new.testzip() is None
    assert old.namelist()==new.namelist()
    assert all(old.read(n)==new.read(n) for n in old.namelist() if n!=DOC)
os.replace(tmp,REVIEWED)
LEDGER.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print('repaired',len(cand),'paragraphs')
for c in cand: print(c['locator'],c['para_id'])
