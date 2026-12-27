from pathlib import Path
from zipfile import ZipFile
from xml.sax.saxutils import escape
import json,hashlib,re,html,copy,urllib.request,concurrent.futures
D=Path('w12-13-recovery');D.mkdir(exist_ok=True);F=D/'files';F.mkdir(exist_ok=True)
SRC=Path('colleague-w14-16/base.docx')
if not SRC.exists(): SRC=Path('w08-11-recovery/old-base.docx')
SHA=lambda b:hashlib.sha256(b).hexdigest()
assert SHA(SRC.read_bytes())=='38382a6246d335ae4376d88e7f5c1be74e4adc7dde369094be4bc91263f9c6d4'
ref='39ea0db4c5ee7a11a5c25ab8389c7f655f320d86'
files=[f'native-rows-{i:02}.json'for i in range(1,10)]+['native-pilot-report.json','native-extra-selection.json','native-pilot-extra-report.json','style-round2-selection.json','style-round2-report.json','native-closure-selection.json','closure-54-report.json','native-closure-003-selection.json','closure-26-report.json','native-closure-004-selection.json','closure-19-report.json','native-closure-005-selection.json','closure-12-report.json']
def get(f):
 if not (F/f).exists():(F/f).write_bytes(urllib.request.urlopen(f'https://raw.githubusercontent.com/theholyhummer/axiomatic-review/{ref}/review/work-in-progress/dot-w12-13/{f}').read())
with concurrent.futures.ThreadPoolExecutor(6) as ex:list(ex.map(get,files))
WT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
def parts(x):return [html.unescape((m[2]or b'').decode())for m in re.finditer(WT,x,re.S)]
def apply(src,out,rows,expected=None):
 ids={r['id']:r for r in rows};assert len(ids)==len(rows)
 P=re.compile(rb'<w:p\b[^>]*w14:paraId="('+b'|'.join(k.encode()for k in ids)+rb')"[^>]*>.*?</w:p>',re.S);edits={}
 def ed(m):
  k=m[1].decode();r=ids[k];old=m.group();assert parts(old)==r['old_slots'],(k,parts(old),r['old_slots'])
  if 'new_slots' in r:slots=r['new_slots']
  else:
   slots=[''for _ in r['old_slots']];slots[next(i for i,v in enumerate(r['old_slots'])if v)]=r['after']
  it=iter(slots)
  def sub(t):
   v=next(it);oldtxt=html.unescape((t[2]or b'').decode())
   if v==oldtxt:return t.group()
   if t[4]:assert not v;return t.group()
   start=t[1]
   if v and (v[0].isspace()or v[-1].isspace())and b'xml:space='not in start:start=start[:-1]+b' xml:space="preserve">'
   return start+escape(v).encode()+t[3]
  new=re.sub(WT,sub,old,flags=re.S);assert parts(new)==slots and ''.join(parts(new))==r['after'];edits[k]=(old,new);return new
 with ZipFile(src)as z:
  x=z.read('word/document.xml');y=P.sub(ed,x);assert set(edits)==set(ids);assert P.sub(lambda m:edits[m[1].decode()][0],y)==x
  with ZipFile(out,'w')as w:
   w.comment=z.comment
   for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml'else z.read(i.filename))
  with ZipFile(out)as w:assert all(w.read(i)==z.read(i)for i in z.namelist()if i!='word/document.xml') and w.testzip() is None
 got=SHA(out.read_bytes());print(out.name,len(rows),got,flush=True)
 if expected:assert got==expected,(out,got,expected)
 return {'base_sha256':SHA(src.read_bytes()),'candidate_sha256':got,'changed':len(rows),'inverse_exact':True,'all_other_parts_exact':True,'anchors':list(ids)}
base_rows=[r for f in sorted(F.glob('native-rows-*.json'))for r in json.load(open(f))['rows']]
assert len(base_rows)==354
reports=[]
p1=D/'prior354.docx';reports.append(apply(SRC,p1,base_rows,json.load(open(F/'native-pilot-report.json'))['candidate_sha256']))
p2=D/'prior374.docx';extra=json.load(open(F/'native-extra-selection.json'))['selected'];reports.append(apply(p1,p2,extra,json.load(open(F/'native-pilot-extra-report.json'))['candidate_sha256']))
p3=D/'prior374-style.docx';style=json.load(open(F/'style-round2-selection.json'))['selected'];reports.append(apply(p2,p3,style,json.load(open(F/'style-round2-report.json'))['candidate_sha256']))
closures=[]
for sel,rpt in [('native-closure-selection.json','closure-54-report.json'),('native-closure-003-selection.json','closure-26-report.json'),('native-closure-004-selection.json','closure-19-report.json'),('native-closure-005-selection.json','closure-12-report.json')]:
 rows=json.load(open(F/sel))['selected'];closures+=rows;reports.append(apply(SRC,D/(rpt.replace('report.json','reconstructed.docx')),rows,json.load(open(F/rpt))['candidate_sha256']))
assert len(closures)==111
assert not {r['id']for r in closures}&{r['id']for r in base_rows+extra}
reports.append(apply(p3,D/'prior485-reconciled.docx',closures,'431f60620a1c5059562c96499a8e803275862d2195fb4dcac340ba34d59fbc60'))
(D/'native-reconstruction-report.json').write_text(json.dumps(reports,indent=2))
(D/'prior485-anchors.json').write_text(json.dumps([r['id']for r in base_rows+extra+closures],indent=2))
