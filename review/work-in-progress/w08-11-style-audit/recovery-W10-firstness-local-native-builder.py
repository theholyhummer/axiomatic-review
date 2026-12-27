from pathlib import Path
from zipfile import ZipFile
from xml.sax.saxutils import escape
from lxml import etree
import sys,json,re,html,hashlib,urllib.request,copy
D=Path('w10-firstness-local-recovery');D.mkdir(exist_ok=True)
BASE=Path('colleague-w14-16/base.docx')
SRC=Path(sys.argv[1]) if len(sys.argv)>1 else BASE
EXPECTED=sys.argv[2] if len(sys.argv)>2 else '38382a6246d335ae4376d88e7f5c1be74e4adc7dde369094be4bc91263f9c6d4'
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(BASE.read_bytes())=='38382a6246d335ae4376d88e7f5c1be74e4adc7dde369094be4bc91263f9c6d4'
assert sha(SRC.read_bytes())==EXPECTED
f=D/'draft.tsv'
if not f.exists():f.write_bytes(urllib.request.urlopen('https://raw.githubusercontent.com/theholyhummer/axiomatic-review/753fc5091d6e8d9c3aee83440122a4993fce25b7/review/work-in-progress/w08-11-style-audit/recovery-W10-lemma1-17-local-proof-drafts-NOT-APPLIED.tsv').read())
draft=dict(l.split('\t',1) for l in f.read_text().splitlines()); assert len(draft)==17
draft['3A1DAF57']=draft['3A1DAF57'].replace('من جهة كونها عين الرفع المفروض','من جهة تعيّنها بالصورة التي فرض رفعها')
WT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
def slots(x):return [html.unescape((m[2]or b'').decode())for m in re.finditer(WT,x,re.S)]
def pat(k):return re.compile(rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',re.S)
def find(x,k):
 a=pat(k).findall(x);assert len(a)==1,k;return a[0]
def change(old,v):
 sl=slots(old);ns=['']*len(sl);ns[next(i for i,x in enumerate(sl)if x)]=v;it=iter(ns)
 def sub(m):
  v=next(it);o=html.unescape((m[2]or b'').decode())
  if v==o:return m.group()
  if m[4]:assert not v;return m.group()
  st=m[1]
  if v and (v[0].isspace()or v[-1].isspace())and b'xml:space='not in st:st=st[:-1]+b' xml:space="preserve">'
  return st+escape(v).encode()+m[3]
 nn=re.sub(WT,sub,old,flags=re.S);assert ''.join(slots(nn))==v;return nn
with ZipFile(BASE)as z:b=z.read('word/document.xml')
with ZipFile(SRC)as z:x=z.read('word/document.xml')
y=x;rows=[]
for k,v in draft.items():
 old=find(y,k);src_old=''.join(slots(old));base_old=''.join(slots(find(b,k)))
 # Source may be B26, whose already-reviewed surrounding context is preserved.
 # If a target differs from old base, report it as explicit changed overlap;
 # caller must review before merge. The candidate is always isolated NOT FINAL.
 nn=change(old,v);assert y.count(old)==1;y=y.replace(old,nn,1)
 rows.append({'anchor':k,'base_text':base_old,'before':src_old,'after':v,'prior_text_differs':src_old!=base_old,'old_xml':old.decode(),'new_xml':nn.decode(),'before_xml_sha256':sha(old),'after_xml_sha256':sha(nn)})
undo=y
for row in reversed(rows):
 p=row['new_xml'].encode();assert undo.count(p)==1;undo=undo.replace(p,row['old_xml'].encode(),1)
assert undo==x
out=D/'w10-firstness-local-candidate-NOT-FINAL.docx'
with ZipFile(SRC)as z,ZipFile(out,'w')as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml'else z.read(i.filename))
with ZipFile(SRC)as z,ZipFile(out)as w:
 assert all(w.read(i)==z.read(i)for i in z.namelist()if i!='word/document.xml')and w.testzip() is None
 ns={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
 ids=etree.fromstring(y).xpath('.//w:p/@w14:paraId',namespaces=ns);assert len(ids)==len(set(ids))
(D/'native-report.json').write_text(json.dumps({'status':'NOT FINAL, W10 lemma intermediate proof repair only; author global firstness 18-23 held','source_sha256':EXPECTED,'candidate_sha256':sha(out.read_bytes()),'inverse_exact':True,'other_parts_exact':True,'rows':rows},ensure_ascii=False,indent=2))
(D/'model-input.json').write_text(json.dumps([{'anchor':r['anchor'],'version':p,'text':r[p]}for r in rows for p in ['before','after']],ensure_ascii=False,indent=2))
print(sha(out.read_bytes()),len(rows),[r['anchor']for r in rows if r['prior_text_differs']])
