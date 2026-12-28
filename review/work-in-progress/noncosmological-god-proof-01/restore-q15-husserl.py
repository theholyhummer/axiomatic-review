#!/usr/bin/env python3
# Restore exact previously verified META+physics and Husserl v2 from durable source assets.
# No proof changes, no source-guard bypass. Run in root writable environment.
import base64,hashlib,io,tarfile,zipfile,copy,json,subprocess,sys
from pathlib import Path
from lxml import etree as E
root=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else root/'recovered-critique'
out.mkdir(parents=True,exist_ok=True)
sha=lambda x:hashlib.sha256(x).hexdigest()
arc=root/'w08-archives'
def archive(pattern,expected):
 paths=sorted(arc.glob(pattern));assert paths,pattern
 b=base64.b64decode(b''.join(p.read_bytes() for p in paths));assert sha(b)==expected,(pattern,sha(b))
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:gz') as t:return {m.name:t.extractfile(m).read() for m in t.getmembers() if m.isfile()}
def exact_insert(base,ins,fin,m,expected,doc_after=None,foot_after=None):
 assert sha(base)==m['base_sha']
 z=zipfile.ZipFile(io.BytesIO(base));d=z.read('word/document.xml');f=z.read('word/footnotes.xml')
 assert sha(d)==m['document_before'] and sha(f)==m['footnote_before']
 i=m['document_pos'];j=m['footnote_pos']
 d2=d[:i]+ins+d[i:];f2=f[:j]+fin+f[j:]
 assert sha(d2)==(doc_after or m['document_after'])
 assert sha(f2)==(foot_after or m['footnote_after'])
 assert d2[:i]+d2[i+len(ins):]==d and f2[:j]+f2[j+len(fin):]==f
 for b in (d2,f2):E.fromstring(b)
 buf=io.BytesIO()
 with zipfile.ZipFile(buf,'w') as w:
  for p in z.infolist():w.writestr(copy.copy(p),d2 if p.filename=='word/document.xml' else f2 if p.filename=='word/footnotes.xml' else z.read(p.filename))
 b=buf.getvalue();assert sha(b)==expected,sha(b)
 with zipfile.ZipFile(io.BytesIO(b)) as w:
  assert w.testzip() is None
  assert all(w.read(k)==z.read(k) for k in z.namelist() if k not in ('word/document.xml','word/footnotes.xml'))
 return b
# Native Husserl final v2 uses final document insertion, original footnote insertion.
h0=archive('native-model-checkpoint.tar.gz.b64.part*','f4acf70e4e2cadba4e415309c93be1ff4418230c657f86740064ecf3eff2f7c3')
h2=archive('closure-v2-checkpoint.tar.gz.b64.part*','d2dd3031172765ba7b4484330d711d6908d31d24dac5abcf0383278de8a79858')
m=json.loads(h0['native-manifest.json']);m2=json.loads(h2['husserl-closure-native-report.json'])
assert sha(h2['insert-document-v2.xml'])=='5c09a4d1ce60208df904d773450aa52a406643c6e3f91c397e3fe77a925a812a'
assert sha(h0['insert-footnotes.xml'])==m['note_insertion_sha']
h=exact_insert((root/'broad-7a283dd2.docx').read_bytes(),h2['insert-document-v2.xml'],h0['insert-footnotes.xml'],m,m2['candidate_sha'],m2['document_after'])
(out/'husserl-v2.docx').write_bytes(h);print('HUSSERL',sha(h),flush=True)
# Exact original META pipeline; immutable commit and verified reviewed file.
u='https://raw.githubusercontent.com/theholyhummer/axiomatic-review/5015bd10ea05c266d386f3c4d994eaaf73af4d0b/review/work-in-progress/meta-objections-01/'
md=out/'meta-source';md.mkdir(exist_ok=True)
for k in ('build.py','draft-C.txt','host-C.txt','notes.json'):
 (md/k).write_bytes(subprocess.check_output(['curl','-fsSL','--retry','2','--max-time','45',u+k]))
src=root/'edits/r2-reviewed.docx';assert sha(src.read_bytes())=='0f8bc664001a9e2bfd36166208f2138f609b1be1d52c4c478b8f714040d7ef96'
subprocess.run([sys.executable,str(md/'build.py'),str(src),str(out/'meta-v7.docx'),'C'],check=True)
mb=(out/'meta-v7.docx').read_bytes();assert sha(mb)=='362fd8f5ca1957d61006238e600da2bc8b5a60dba357c3ee1f1aa53713aea69a'
p=archive('root-native.[a-d][a-d].b64','59a32db0953bcaf4b919a46d3c73cf7ade93bf22aaaee79505ea958a8137411a')
pm=json.loads(p['native-manifest.json'])
assert sha(p['insert-document.xml'])==pm['insertion_sha'] and sha(p['insert-footnotes.xml'])==pm['note_insertion_sha']
pb=exact_insert(mb,p['insert-document.xml'],p['insert-footnotes.xml'],pm,pm['candidate_sha'])
(out/'physics-native-pilot.docx').write_bytes(pb);print('META+PHYSICS',sha(pb),flush=True)
