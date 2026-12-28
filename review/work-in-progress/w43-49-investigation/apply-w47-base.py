from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json,re,html,copy,hashlib
from xml.sax.saxutils import escape
D=Path(__file__).parent;src=Path('restored-root/broad-7a283dd2.docx');out=D/'w47-native-base.docx';W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';h=lambda x:hashlib.sha256(x).hexdigest();assert h(src.read_bytes())=='7a283dd2a3182342c1f9ded30f97a9d14ca5ce112cd966045d17e5f2d2df4018';rows={q['id']:q for q in json.load(open(D/'w47-base.json'))['rows']};PAT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
with ZipFile(src)as z:
 x=z.read('word/document.xml');P=re.compile(rb'<w:p\b[^>]*w14:paraId="('+b'|'.join(k.encode()for k in rows)+rb')"[^>]*>.*?</w:p>',re.S);edits={}
 def sub(m):
  k=m[1].decode();q=rows[k];ts=list(re.finditer(PAT,m.group(),re.S));assert len(ts)==1;assert html.unescape(ts[0][2].decode())==q['before'];new=re.sub(PAT,lambda a:a[1]+escape(q['after']).encode()+a[3],m.group(),flags=re.S);edits[k]=(m.group(),new);return new
 y=P.sub(sub,x);assert len(edits)==20 and P.sub(lambda m:edits[m[1].decode()][0],y)==x
 with ZipFile(out,'w')as o:
  o.comment=z.comment
  for n in z.infolist():o.writestr(copy.copy(n),y if n.filename=='word/document.xml'else z.read(n.filename))
 with ZipFile(out)as o:assert o.testzip()is None and all(z.read(n)==o.read(n)for n in z.namelist()if n!='word/document.xml')
 rep={'base_sha256':h(src.read_bytes()),'candidate_sha256':h(out.read_bytes()),'changed_ids':list(edits),'exact_inverse':True,'other_zip_members_exact':True};(D/'w47-base-report.json').write_text(json.dumps(rep,indent=1));print(rep)
