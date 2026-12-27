#!/usr/bin/env python3
import argparse,json,zipfile,hashlib,copy
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--base',default='root-no-deferral/broad-native-pilot.docx');p.add_argument('--patch-dir',default='.');p.add_argument('--out',default='batch-009-pilot.docx');a=p.parse_args()
D=Path(a.patch_dir);base=Path(a.base);out=Path(a.out)
sha=lambda x:hashlib.sha256(x).hexdigest()
files=['batch-001-broad-corrected.json']+[f'batch-{n:03d}-native-candidate.json' for n in (2,3,6,7,8,11,9)]
assert sha(base.read_bytes())=='7a283dd2a3182342c1f9ded30f97a9d14ca5ce112cd966045d17e5f2d2df4018'
with zipfile.ZipFile(base) as z:
 raw=z.read('word/document.xml')
 for f in files:
  r=json.load(open(D/f))['patch']; assert sha(raw)==r['base_xml_sha256'],f
  for e in r['edits']:
   o=e['old'].encode();n=e['new'].encode();assert sha(o)==e['old_sha256'] and sha(n)==e['new_sha256'];assert raw.count(o)==1,(f,e['anchor']);raw=raw.replace(o,n,1)
  assert sha(raw)==r['candidate_xml_sha256'],f
  print(f,sha(raw),flush=True)
 with zipfile.ZipFile(out,'w') as w:
  w.comment=z.comment
  for i in z.infolist():w.writestr(copy.copy(i),raw if i.filename=='word/document.xml' else z.read(i.filename))
 assert sha(out.read_bytes())==r['candidate_sha256'],sha(out.read_bytes())
 with zipfile.ZipFile(out) as w:assert all(w.read(i)==z.read(i) for i in z.namelist() if i!='word/document.xml')
 print(sha(out.read_bytes()),flush=True)
