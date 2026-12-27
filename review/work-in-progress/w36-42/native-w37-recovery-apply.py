from pathlib import Path
from zipfile import ZipFile
import re,copy,hashlib,json,html
from xml.sax.saxutils import escape
D=Path('w36-42-global');src=Path('w36-42-global/w37-relation-root-w36-rails-pilot-NOT-RELEASE.docx');out=D/'w37-recovered-text-pilot-NOT-RELEASE.docx';L={'base_sha256':'449b644eba8e4818c55f2bac31e7984a69d929424485da3eec39b39de56b12a1','selected':sum([json.load(open(D/n))['selected'] for n in ['native-w36-batch12-selection.json','native-w36-batch13-selection.json']+[f'native-w37-batch{k:02}-selection.json' for k in range(5,12)]],[])};sha=lambda b:hashlib.sha256(b).hexdigest();assert sha(src.read_bytes())==L['base_sha256'];edits={}
WTPAT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
def parts(x):return [html.unescape((m[2] or b'').decode('utf-8')) for m in re.finditer(WTPAT,x,re.S)]
rows={x['id']:x for x in L['selected']}
ID=b'|'.join(k.encode() for k in rows)
P=re.compile(rb'<w:p\b[^>]*w14:paraId="('+ID+rb')"[^>]*>.*?</w:p>',re.S)
def edit(m):
 k=m[1].decode();r=rows[k];old=m.group();assert k not in edits;assert parts(old)==r['old_slots'],(k,parts(old),r['old_slots'])
 slots=r['new_slots'];it=iter(slots)
 def sub(t):
  v=next(it);oldtxt=html.unescape((t[2] or b'').decode())
  if v==oldtxt:return t.group()
  if t[4]:assert not v;return t.group()
  start=t[1]
  if v and (v[0].isspace() or v[-1].isspace()) and b'xml:space=' not in start:start=start[:-1]+b' xml:space="preserve">'
  return start+escape(v).encode()+t[3]
 new=re.sub(WTPAT,sub,old,flags=re.S);assert parts(new)==slots;assert ''.join(parts(new))==r['after'];edits[k]=(old,new);return new
with ZipFile(src) as z:
 x=z.read('word/document.xml');y=P.sub(edit,x)
 assert set(edits)==set(rows)
 inv=P.sub(lambda m:edits[m[1].decode()][0] if m.group()==edits[m[1].decode()][1] else (_ for _ in ()).throw(ValueError('inverse mismatch')),y)
 assert inv==x
 from lxml import etree as ET
 ET.fromstring(y)
 for n in z.namelist():
  if n.endswith(('.xml','.rels')) and n!='word/document.xml': ET.fromstring(z.read(n))
 with ZipFile(out,'w') as w:
  w.comment=z.comment
  for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
 with ZipFile(out) as w:assert w.namelist()==z.namelist() and all(w.read(i)==z.read(i) for i in z.namelist() if i!='word/document.xml') and w.testzip() is None
report={'old_sha256':sha(src.read_bytes()),'candidate_sha256':sha(out.read_bytes()),'changed':len(edits),'anchors':list(edits),'inverse_document_xml_byte_exact':True,'all_other_parts_exact':True,'candidate_status':'NOT RELEASE: isolated local edits; held original paragraphs untouched'}
D.joinpath('w37-recovered-text-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));D.joinpath('w37-recovered-text-anchors.txt').write_text('\n'.join(report['anchors']))
print(report['changed'],report['candidate_sha256'])


