"""Rebase exact E13 + later source-role/polemic rows over verified EC+C5+Avicenna host."""
from pathlib import Path
import re,zipfile,copy,hashlib,sys,json
from lxml import etree as E
P=Path(__file__).parent;S=lambda b:hashlib.sha256(b).hexdigest()
a0=P/'candidate-550ad-plus-EC-C5-Avicenna.docx';a1=P/'candidate-550ad-plus-EC-C5-Avicenna-E13.docx';a2=P/'candidate-550ad-plus-EC-final-local.docx'
host,out=map(Path,sys.argv[1:]);docs=[zipfile.ZipFile(p).read('word/document.xml') for p in [a0,a1,a2,host]]
x0,x1,x2,x=docs;xold=x
assert S(a0.read_bytes())=='7336cef9072437d31434b453f5921edb6f77e4007a0b8bc73ee85a5ada358830'
assert S(a1.read_bytes())=='ae438ec73743a78ed5ee1715c0a016c2b7a83c2d3d43415831f5ed72518958bf'
def a(x,k):
 r=list(re.finditer(rb'<w:p(?=\s)[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',x,re.S));assert len(r)==1,(k,len(r));return r[0].group()
led1=json.loads((P/'e13-native-reconstruction-report.json').read_text())['ledger']
ids1=[r['anchor']for r in led1 if 'before'in r]
led2=json.loads((P/'later-native-report.json').read_text())['ledger']
ids2=[r['anchor']for r in led2]
ops=[];skipped=[]
for ids,b,c,label in [(ids1,x0,x1,'E13'),(ids2,x1,x2,'later')]:
 for k in ids:
  old,new=a(b,k),a(c,k);assert old!=new
  current=a(x,k)
  if current==new:skipped.append((label,k));continue
  assert current==old,(label,k,S(current),S(old))
  assert x.count(old)==1
  x=x.replace(old,new,1);ops.append((label,k,old,new))
inv=x
for label,k,p,q in reversed(ops):assert inv.count(q)==1;inv=inv.replace(q,p,1)
assert inv==xold
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out,'w')as o:
 o.comment=z.comment
 for i in z.infolist():o.writestr(copy.copy(i),x if i.filename=='word/document.xml'else z.read(i.filename))
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out)as o:
 assert set(i for i in z.namelist()if z.read(i)!=o.read(i))<={'word/document.xml'}
 with o.open('word/document.xml')as f:
  for _,elem in E.iterparse(f,events=('end',),huge_tree=True):elem.clear()
print(json.dumps({'input_sha':S(host.read_bytes()),'output_sha':S(out.read_bytes()),'applied':len(ops),'skipped':len(skipped),'exact_inverse':True,'all_notes_and_other_members_exact':True},indent=2))
