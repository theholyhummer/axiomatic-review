from pathlib import Path
from zipfile import ZipFile
import re,copy,hashlib,json
D=Path(__file__).parent;src=D/'w47-native-game-candidate.docx';out=D/'w47-native-final-candidate.docx';h=lambda b:hashlib.sha256(b).hexdigest()
ids=['270BF31E','63006FD4','2A4A08B5','61CD04B8','624C06B1','2482C3DE']
with ZipFile(src)as z:
 x=z.read('word/document.xml');P=re.compile(rb'<w:p\b[^>]*w14:paraId="('+b'|'.join(k.encode()for k in ids)+rb')"[^>]*>.*?</w:p>',re.S);edits={}
 def sub(m):
  s=m.group();y,n=re.subn(rb'<w:pBdr(?:\s[^>]*?)?>.*?</w:pBdr>',b'',s,flags=re.S);assert n==1;edits[m[1].decode()]=(s,y);return y
 y=P.sub(sub,x);assert len(edits)==6 and P.sub(lambda m:edits[m[1].decode()][0],y)==x
 with ZipFile(out,'w')as o:
  o.comment=z.comment
  for i in z.infolist():o.writestr(copy.copy(i),y if i.filename=='word/document.xml'else z.read(i.filename))
 with ZipFile(out)as o:assert o.testzip()is None and all(z.read(n)==o.read(n)for n in z.namelist()if n!='word/document.xml')
 r={'base_sha256':h(src.read_bytes()),'candidate_sha256':h(out.read_bytes()),'removed_stale_border_ids':ids,'exact_inverse':True,'other_zip_members_exact':True};(D/'w47-layout-keep-report.json').write_text(json.dumps(r,indent=1));print(r)
