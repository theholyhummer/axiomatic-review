"""Remove the obsolete editorial note between objections Aq and Ash."""
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
from copy import copy
import hashlib,json,os
from apply_verified_edits import source_paragraphs,apply_edits,DOCUMENT

ROOT=Path(__file__).resolve().parents[1]
src=ROOT/'source/r2.docx'
out=ROOT/'edits/r2-reviewed.docx'
ledger=ROOT/'edits/approved.json'
digest='326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'
assert hashlib.sha256(src.read_bytes()).hexdigest()==digest
oldledger=json.loads(ledger.read_text(encoding='utf-8'))
with ZipFile(src) as z: raw=z.read(DOCUMENT)
with ZipFile(out) as z: old=z.read(DOCUMENT)
assert apply_edits(raw,oldledger)==old
targets={'25F6D927':739,'0798D556':740,'48BE35C2':741}
assert not any(e['para_id'] in targets for e in oldledger)
anchors=source_paragraphs(raw,set(targets))
assert set(anchors)==set(targets)
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
def paragraphs(xml):
    return [(p.attrib.get(W14+'paraId'),ET.tostring(p)) for p in ET.fromstring(xml).iter(W+'p')]
orig=ET.fromstring(raw)
byid={p.attrib.get(W14+'paraId'):p for p in orig.iter(W+'p')}
notes=[]
for pid,n in targets.items():
    p=anchors[pid]
    assert p.ordinal==n
    node=byid[pid]
    for tag in (M+'oMath',W+'fldChar',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'drawing',W+'footnoteReference',W+'endnoteReference'):
        assert not list(node.iter(tag)),(pid,tag)
    notes.append({'locator':f'document:{n:05d}','para_id':pid,'status':'approved','kind':'editorial_note_removed','runs':[],
        'remove_paragraph_sha256':hashlib.sha256(raw[p.start:p.stop]).hexdigest(),
        'evidence':[f'document:{n:05d}','review/objection-numbering-note.md'],
        'inference_effect':'حذف ملاحظة تحريرية عن تبديل نمط ترقيم الاعتراضات دون مساس بحججها',
        'dependent_review':'review/objection-numbering-note.md'})
newledger=oldledger+notes
new=apply_edits(raw,newledger)
assert paragraphs(new)==[(i,p) for i,p in paragraphs(old) if i not in targets], 'Unexpected paragraph change'
assert [ET.tostring(e) for e in ET.fromstring(new).iter(M+'oMath')]==[ET.tostring(e) for e in ET.fromstring(old).iter(M+'oMath')]
assert b'312F8275' in new and b'0540D239' in new
tmp=out.with_suffix('.tmp')
with ZipFile(out) as a,ZipFile(tmp,'w') as z:
    z.comment=a.comment
    for info in a.infolist():
        z.writestr(copy(info),new if info.filename==DOCUMENT else a.read(info))
with ZipFile(out) as a,ZipFile(tmp) as z:
    assert z.testzip() is None
    assert z.namelist()==a.namelist()
    assert all(z.read(n)==a.read(n) for n in a.namelist() if n!=DOCUMENT)
ledger.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
os.replace(tmp,out)
print('Verified changed paragraphs: 3')
print('Removed editorial note only: document:00739–00741')
print('Preserved remaining paragraphs:',len(paragraphs(new)))
print('Preserved all math objects and other Word package parts')
