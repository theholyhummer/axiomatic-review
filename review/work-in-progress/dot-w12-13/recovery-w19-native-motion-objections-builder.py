from pathlib import Path
from zipfile import ZipFile
from xml.sax.saxutils import escape
from lxml import etree
import json,hashlib,re,html,copy,urllib.request,sys
D=Path('w19-recovery');D.mkdir(exist_ok=True)
SRC=Path('colleague-w14-16/base.docx')
COL=Path('colleague-w8-20/candidate3209-r24-NOT-FINAL.docx')
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(SRC.read_bytes())=='38382a6246d335ae4376d88e7f5c1be74e4adc7dde369094be4bc91263f9c6d4'
assert sha(COL.read_bytes())=='bb17e6355be3fef5d5bb8e509dbf354c57878440f5cb0162a324941a4d82e2b2'
baseurl='https://raw.githubusercontent.com/theholyhummer/axiomatic-review/'
path='review/work-in-progress/dot-w12-13/'
def get(ref,name):
 f=D/name
 if not f.exists(): f.write_bytes(urllib.request.urlopen(baseurl+ref+'/'+path+name).read())
 return f
ref='39ea0db4c5ee7a11a5c25ab8389c7f655f320d86'
read=lambda p:json.load(open(p))
n=read(get(ref,'w19-w19-global-native-selection.json'))['selected']
p=read(get(ref,'w19-signal-native-selection.json'))['selected']
assert len(n)==42 and len(p)==2
WT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
def slots(b):return [html.unescape((m[2]or b'').decode())for m in re.finditer(WT,b,re.S)]
def preg(k): return re.compile(rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',re.S)
def extract(x,k): 
 m=preg(k).search(x);assert m,k;return m.group()
def setslots(old,newslots):
 assert len(slots(old))==len(newslots)
 it=iter(newslots)
 def sub(m):
  v=next(it);o=html.unescape((m[2]or b'').decode())
  if v==o:return m.group()
  if m[4]:assert not v;return m.group()
  st=m[1]
  if v and (v[0].isspace()or v[-1].isspace())and b'xml:space='not in st:st=st[:-1]+b' xml:space="preserve">'
  return st+escape(v).encode()+m[3]
 out=re.sub(WT,sub,old,flags=re.S);assert slots(out)==newslots
 return out
def replace_text(old,val):
 oldslots=slots(old);ns=['']*len(oldslots);ns[next(i for i,v in enumerate(oldslots)if v)]=val
 return setslots(old,ns)
def write(src,out,y):
 with ZipFile(src)as z,ZipFile(out,'w')as w:
  w.comment=z.comment
  for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml'else z.read(i.filename))
 with ZipFile(src)as z,ZipFile(out)as w:
  assert all(w.read(i)==z.read(i)for i in z.namelist()if i!='word/document.xml')and w.testzip()is None
 return sha(out.read_bytes())
with ZipFile(SRC)as z: x=z.read('word/document.xml')
with ZipFile(COL)as z: cx=z.read('word/document.xml')
def prior(rows,out,expected=None):
 y=x;edits=[]
 for r in rows:
  k=r['id'];old=extract(y,k);assert slots(old)==r['old_slots'],k
  nn=setslots(old,r['new_slots']); assert ''.join(slots(nn))==r['after'],k
  assert y.count(old)==1;y=y.replace(old,nn,1);edits.append((k,old,nn))
 undo=y
 for k,old,nn in reversed(edits):assert undo.count(nn)==1;undo=undo.replace(nn,old,1)
 assert undo==x
 got=write(SRC,out,y)
 if expected:assert got==expected,(got,expected)
 return y,edits,got
_,_,g=prior(n,D/'w19-prior42.docx','7bde71f366306469aa3caa15384ddad4a3710e98acbb00915ae7e55c88fef50e')
_,_,h=prior(p,D/'w19-prior2.docx','4ec349089ddf92148ee095fcf95743c1577f01d4a2b854329dd23abe4c3fc5d9')
assert not set(r['id']for r in n)&set(r['id']for r in p)
y,base_edits,i=prior(n+p,D/'w19-prior44.docx')
new={}
for ref,name in [('80f2b88a933b91f3a99c1d65238e435b2904ce52','recovery-w19-local-objection-drafts-NOT-APPLIED.tsv'),('11a278e940bf66bc90d58fc2e27107807ebc98c4','recovery-w19-t11-13-proof-drafts-NOT-APPLIED.tsv')]:
 for l in get(ref,name).read_text().splitlines():
  k,t=l.split('\t',1);assert k not in new;new[k]=t
for l in get('fe4609311c5b1ba936449555117afd65eba4798c','recovery-w19-motion-sections-30-drafts-NOT-APPLIED.tsv').read_text().splitlines():
 k,t=l.split('\t',1);assert k not in new;new[k]=t
for l in get('70f57335221d5031a1d63681d6dd7278d7079f6d','recovery-w19-motion-objections-signals13-NOT-APPLIED.tsv').read_text().splitlines():
 k,t=l.split('\t',1);assert k not in new;new[k]=t.replace('خُلّيت فيه جهة القبول','بقيت فيه جهة القبول')
assert len(new)==54
# 7 existing targets; 4 inserted proof/answer bodies, 3 new literal headings.
existing=[k for k in new if preg(k).search(x)]
assert len(existing)==50
edits=[]
for k in existing:
 old=extract(y,k)
 nn=replace_text(old,new[k])
 assert y.count(old)==1;y=y.replace(old,nn,1);edits.append((k,old,nn))
insertions=[]
for first,last,dest in [('63E180AF','63E180B0','573CE0E8'),('63E180B1','63E180B2','558D0A1C'),('63E180B3','63E180B4','394824B8'),('6C19D001','6C19D001','36AA71F9')]:
 a=preg(first).search(cx);b=preg(last).search(cx);assert a and b 
 block=cx[a.start():b.end()]
 # exact source fragment, with level/style retained; no new footnotes or rels.
 assert b'w:footnoteReference' not in block and b'r:embed' not in block and b'r:id=' not in block
 for k in [first,last]:
  assert not preg(k).search(y),k
 if last!=first:
  assert ''.join(slots(extract(block,first)))=='برهان التعريف'
 old=extract(block,last); nn=replace_text(old,new[last]); assert block.count(old)==1;block=block.replace(old,nn,1)
 z=preg(dest).search(y);assert z;y=y[:z.start()]+block+y[z.start():];insertions.append({'first':first,'last':last,'before':dest,'xml':block.decode(),'sha256':sha(block)})
out=D/'w19-motion-objections-closure-candidate-NOT-FINAL.docx'
got=write(SRC,out,y)
undo=y
for r in reversed(insertions):
 b=r['xml'].encode();assert undo.count(b)==1;undo=undo.replace(b,b'',1)
for k,old,nn in reversed(edits+[]):assert undo.count(nn)==1;undo=undo.replace(nn,old,1)
for k,old,nn in reversed(base_edits):assert undo.count(nn)==1;undo=undo.replace(nn,old,1)
assert undo==x
ns={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
e=etree.fromstring(y);ids=e.xpath('.//w:p/@w14:paraId',namespaces=ns);assert len(ids)==len(set(ids))
# Only distinct changed anchors; insertions before text are from colleague, not author body.
all_existing=set(r['id']for r in n+p)|set(existing)
assert len(all_existing)==82
all_new=set(new)-set(existing)
assert len(all_new)==4
rows=[]
for k in sorted(all_existing):
 old=extract(x,k);nn=extract(y,k);rows.append({'anchor':k,'source':'old_base','before':''.join(slots(old)),'after':''.join(slots(nn)),'old_xml':old.decode(),'new_xml':nn.decode(),'before_xml_sha256':sha(old),'after_xml_sha256':sha(nn)})
for k in sorted(all_new):
 old=extract(cx,k);nn=extract(y,k);rows.append({'anchor':k,'source':'colleague_new','before':''.join(slots(old)),'after':''.join(slots(nn)),'old_xml':old.decode(),'new_xml':nn.decode(),'before_xml_sha256':sha(old),'after_xml_sha256':sha(nn)})
model=[{'anchor':r['anchor'],'version':v,'text':r[v]}for r in rows for v in ('before','after')]
assert len(model)==172
(D/'native-report.json').write_text(json.dumps({'old_base_sha':sha(SRC.read_bytes()),'candidate_sha':got,'previous_pilot42':g,'previous_pilot2':h,'prior44_candidate':i,'existing_changed':len(all_existing),'new_prose':4,'new_heading':3,'inverse_document_xml_byte_exact':True,'all_other_parts_exact':True,'rows':rows,'insertions':insertions,'status':'NOT FINAL; exact local repairs only; global appearance bridge remains open'},ensure_ascii=False,indent=2))
(D/'model-input.json').write_text(json.dumps(model,ensure_ascii=False,indent=2))
print(g,h,i,got,len(rows),flush=True)
