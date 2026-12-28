import sys,zipfile,copy,re,hashlib,json,collections
from pathlib import Path
from lxml import etree as E
D=Path(__file__).parent
base=Path(sys.argv[1]);out=Path(sys.argv[2])
H=lambda b:hashlib.sha256(b).hexdigest()
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
oldD=(D/'insert-document.xml').read_bytes();oldF=(D/'insert-footnotes.xml').read_bytes()
mapping={i:8901+i-8652 for i in range(8652,8696)}
def remap(raw,tag):
 def sub(m):return m[1]+str(mapping[int(m[2])]).encode()+m[3]
 return re.sub(rb'(<w:'+tag+rb'\b[^>]*w:id=")(\d+)(")',sub,raw)
newD=remap(oldD,b'footnoteReference');newF=remap(oldF,b'footnote')
assert len(re.findall(rb'<w:footnoteReference\b',newD))==44
assert len(re.findall(rb'<w:footnote\b',newF))==44
with zipfile.ZipFile(base) as z:
 doc=z.read('word/document.xml');ft=z.read('word/footnotes.xml')
 assert doc.count(oldD)==ft.count(oldF)==1
 d2=doc.replace(oldD,newD,1);f2=ft.replace(oldF,newF,1)
 assert d2.replace(newD,oldD,1)==doc and f2.replace(newF,oldF,1)==ft
 oldroot=E.fromstring(ft);docroot=E.fromstring(d2);froot=E.fromstring(f2)
 oldids={int(x.get(W+'id'))for x in oldroot.iter(W+'footnote')};assert not oldids.intersection(mapping.values())
 notes=collections.Counter(int(x.get(W+'id'))for x in froot.iter(W+'footnote'))
 refs=collections.Counter(int(x.get(W+'id'))for x in docroot.iter(W+'footnoteReference'))
 assert max(notes.values())==max(refs.values())==1
 assert set(refs).issubset(notes)
 assert all(refs[x]==notes[x]==1 for x in mapping.values())
 with zipfile.ZipFile(out,'w') as o:
  for i in z.infolist():o.writestr(copy.copy(i),d2 if i.filename=='word/document.xml' else f2 if i.filename=='word/footnotes.xml' else z.read(i.filename))
 with zipfile.ZipFile(out) as o:
  assert o.testzip()is None
  assert all(o.read(i)==z.read(i)for i in z.namelist() if i not in ('word/document.xml','word/footnotes.xml'))
  assert o.read('word/document.xml').replace(newD,oldD,1)==doc
  assert o.read('word/footnotes.xml').replace(newF,oldF,1)==ft
 report={'old_sha':H(base.read_bytes()),'new_sha':H(out.read_bytes()),'note_map':mapping,'document_before':H(doc),'document_after':H(d2),'footnote_before':H(ft),'footnote_after':H(f2),'old_insert_document':H(oldD),'new_insert_document':H(newD),'old_insert_footnotes':H(oldF),'new_insert_footnotes':H(newF),'all_notes_unique':True,'all_references_unique':True,'all_reference_targets_exist':True,'inverse_exact':True}
(D/'collision-repair-manifest.json').write_text(json.dumps(report,indent=2));print(report)
