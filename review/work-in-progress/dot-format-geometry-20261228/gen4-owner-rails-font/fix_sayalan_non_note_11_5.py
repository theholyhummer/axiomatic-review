#!/usr/bin/env python3
"""Exact four native VML label body font corrections only; no text, identities, note refs or shape locations changed."""
import hashlib,json,re,copy,sys
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';H=lambda b:hashlib.sha256(b).hexdigest()
source,out=map(Path,sys.argv[1:3]);assert not out.exists();names={'Sayalan_r1label':'فعلية التحقق','Sayalan_r2label':'الحمل الشائع','Sayalan_l1label':'قوّة الظهور','Sayalan_l2label':'صلوح ظهور مخصوص'};records=[]
with ZipFile(source)as z:
 raw=z.read('word/document.xml');changed=raw;ops=[]
 for id,t in names.items():
  pat=rb'<(?:[\w]+:)?rect\b[^>]*\bid="'+id.encode()+rb'"[^>]*>.*?</(?:[\w]+:)?rect>'
  found=list(re.finditer(pat,changed,re.S));assert len(found)==1,(id,len(found));m=found[0];old=m.group();assert t.encode()in old
  new=old
  for a,b in [(b'<w:sz w:val="23"/>',b'<w:sz w:val="24"/>'),(b'<w:szCs w:val="23"/>',b'<w:szCs w:val="27"/>'),(b'w:line="280"',b'w:line="320"')]:assert new.count(a)==1,(id,a);new=new.replace(a,b)
  assert changed.count(old)==1;changed=changed.replace(old,new,1);ops.append((old,new));records.append({'native_shape_id':id,'exact_text':t,'old_raw_sha':H(old),'new_raw_sha':H(new),'latin_body_pt':12,'arabic_body_pt':13.5,'line_twips':320})
 inverse=changed
 for a,b in reversed(ops):assert inverse.count(b)==1;inverse=inverse.replace(b,a,1)
 assert inverse==raw
 with ZipFile(out,'w')as w:
  w.comment=z.comment
  for info in z.infolist():w.writestr(copy.copy(info),changed if info.filename=='word/document.xml'else z.read(info.filename))
 with ZipFile(out)as w:assert all(w.read(n)==z.read(n)for n in z.namelist()if n!='word/document.xml')
rep={'source_sha':H(source.read_bytes()),'candidate_sha':H(out.read_bytes()),'exact_native_raw_inverse':True,'all_other_zip_parts_exact':True,'four_labels':records};out.with_suffix('.sayalan-font.json').write_text(json.dumps(rep,ensure_ascii=False,indent=2));print(json.dumps(rep,ensure_ascii=False))
