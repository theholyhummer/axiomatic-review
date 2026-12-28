from pathlib import Path
import zipfile, re, hashlib, json, html, copy
from lxml import etree as E
P=Path(__file__).parent
S=lambda b:hashlib.sha256(b).hexdigest()
def load(f):
 z=zipfile.ZipFile(f);return z.read("word/document.xml"),z.read("word/footnotes.xml")
def anchor(d,k):
 m=list(re.finditer(rb'<w:p(?=\s)[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',d,re.S))
 assert len(m)==1,(k,len(m));return m[0]
def block(d):
 return d[anchor(d,'421FE9E6').start():anchor(d,'6C2E0240').start()]
def notes(n):
 out={}
 for m in re.finditer(rb'<w:footnote(?=\s)[^>]*w:id="(-?\d+)"[^>]*>.*?</w:footnote>',n,re.S):
  out.setdefault(m.group(1),[]).append(m.group())
 return out
def output(host,result,d,n):
 with zipfile.ZipFile(host) as z,zipfile.ZipFile(result,"w") as out:
  out.comment=z.comment
  for i in z.infolist():out.writestr(copy.copy(i),d if i.filename=="word/document.xml" else n if i.filename=="word/footnotes.xml" else z.read(i.filename))
 with zipfile.ZipFile(host)as a,zipfile.ZipFile(result)as b:
  assert set(i for i in a.namelist() if a.read(i)!=b.read(i))=={"word/document.xml","word/footnotes.xml"}
 E.fromstring(d);E.fromstring(n)
old=Path('../restored-root/candidate-7cebed.docx');host=Path('../restored-root/candidate-550ad.docx');new=Path('candidate-c403bdf0.docx')
d0,n0=load(old);d1,n1=load(new);dh,nh=load(host)
assert S(old.read_bytes())=='7cebedcf189c553732e6f612e5a10c46f7c7737bd7ae4ef1244dc0bc58150a2d'
assert S(new.read_bytes())=='c403bdf0e4421a70ebc70db74bf5e8df1d9f8fb46d007d565af11967c26cabca'
assert S(host.read_bytes())=='550ad58a2e1eb1366a92128393b93e9b051d3e8a812141ed3352fcf15faace8d'
b0,b1,bh=map(block,(d0,d1,dh));assert b0==bh
assert S(b0)=='6ddffc6cbda7ef5e693ea5caaf72773891f36a0972f52755769c2e9ada5cc0db'
assert S(b1).startswith('0e9abfb9'),S(b1)
dr=dh.replace(b0,b1,1);assert dr.replace(b1,b0,1)==dh
N0,N1,NH=map(notes,(n0,n1,nh));nr=nh
added=set(N1)-set(N0);changed={k for k in N0 if N0[k]!=N1.get(k)}
assert not set(N0)-set(N1)
assert added=={str(i).encode() for i in [7201,7301,7302,7303,7304,7305,7306,7307,7401,7501,7502,7503,7504]}
for k in sorted(changed):
 assert len(NH[k])==len(N0[k])==len(N1[k])==1 and NH[k]==N0[k] and nr.count(N0[k][0])==1,(k,"note collision")
 nr=nr.replace(N0[k][0],N1[k][0],1)
for k in sorted(added,key=int):
 assert k not in NH and dr.count(b'<w:footnoteReference w:id="'+k+b'"')==1,k
 assert len(N1[k])==1
 nr=nr.replace(b'</w:footnotes>',N1[k][0]+b'</w:footnotes>',1)
back=nr
for k in added: back=back.replace(N1[k][0],b'',1)
for k in changed: back=back.replace(N1[k][0],N0[k][0],1)
assert back==nh
result=Path('candidate-550ad-plus-c403.docx');output(host,result,dr,nr)
print("rebase exact",S(result.read_bytes()), "added", sorted(map(int,added)),"changed",sorted(map(int,changed)),flush=True)
P0=json.loads(Path('c5-patch.json').read_text()); d5=dr; patch=[]
ns={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
for row in P0['rows']:
 a=anchor(d5,row['anchor']); raw=a.group(); wt=list(re.finditer(rb'(<w:t(?:\s[^>]*)?>)(.*?)(</w:t>)',raw,re.S));assert len(wt)==1
 m=wt[0];before=html.unescape(m.group(2).decode());assert before==row['before'],(row['anchor'],before)
 rr=raw[:m.start(2)]+html.escape(row['after'],quote=False).encode()+raw[m.end(2):]; assert raw!=rr
 d5=d5[:a.start()]+rr+d5[a.end():];patch.append((raw,rr))
inv=d5
for a,b in reversed(patch):assert inv.count(b)==1;inv=inv.replace(b,a,1)
assert inv==dr
result5=Path('candidate-550ad-plus-c403-plus-C5.docx');output(host,result5,d5,nr)
print("five row exact inverse",S(result5.read_bytes()),flush=True)
# verify exact rail geometry and row number order unchanged, not claim rendered visual gate.
x0=E.fromstring(dr);x5=E.fromstring(d5)
for row in P0['rows']:
 q0=x0.xpath('.//w:p[@w14:paraId=$id]',namespaces=ns,id=row['anchor'])[0];q5=x5.xpath('.//w:p[@w14:paraId=$id]',namespaces=ns,id=row['anchor'])[0]
 t5=q5.xpath('.//w:t',namespaces=ns);assert len(t5)==1 and t5[0].text==row['after'];t5[0].text=row['before']
 assert E.tostring(q0.xpath('ancestor::w:tr[1]',namespaces=ns)[0])==E.tostring(q5.xpath('ancestor::w:tr[1]',namespaces=ns)[0]),row['anchor']
print("five actual Fitch rows rails and XML exact",flush=True)
