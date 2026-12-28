"""Exact raw E/C+C5+Avicenna delta. Usage baseline validated_final host output."""
from pathlib import Path
import zipfile,re,hashlib,copy,sys,json
from lxml import etree as E
baseline,final,host,out=map(Path,sys.argv[1:])
S=lambda b:hashlib.sha256(b).hexdigest()
def load(p):
 with zipfile.ZipFile(p) as z:return z.read('word/document.xml'),z.read('word/footnotes.xml')
def a(x,k):
 r=list(re.finditer(rb'<w:p(?=\s)[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',x,re.S))
 assert len(r)==1,(k,len(r));return r[0]
def ec(x):return x[a(x,'421FE9E6').start():a(x,'6C2E0240').start()]
def av(x):return x[a(x,'7676FC2C').start():a(x,'4DB5089D').start()]
def notes(x):
 r={}
 for m in re.finditer(rb'<w:footnote(?=\s)[^>]*w:id="(-?\d+)"[^>]*>.*?</w:footnote>',x,re.S):
  assert m.group(1) not in r,m.group(1);r[m.group(1)]=m.group()
 return r
d0,n0=load(baseline);d1,n1=load(final);d,n=load(host)
assert S(baseline.read_bytes())=='550ad58a2e1eb1366a92128393b93e9b051d3e8a812141ed3352fcf15faace8d'
assert S(final.read_bytes())=='7336cef9072437d31434b453f5921edb6f77e4007a0b8bc73ee85a5ada358830'
dorig,norig=d,n
applied=[];skipped=[]
for name,fn in [('EC_C5',ec),('Avicenna_intro',av)]:
 old,new=fn(d0),fn(d1);assert old!=new
 actual=fn(d)
 if actual==new:skipped.append(name);continue
 assert actual==old,(name,S(actual),S(old))
 assert d.count(old)==1
 d=d.replace(old,new,1);applied.append((name,old,new))
N0,N1,N=map(notes,(n0,n1,n));added=set(N1)-set(N0);changed={k for k in N0 if N0[k]!=N1[k]}
assert not set(N0)-set(N1)
assert added=={str(i).encode()for i in [7201,7301,7302,7303,7304,7305,7306,7307,7401,7501,7502,7503,7504]}
assert changed=={b'54',b'60',b'61'}
ops=[]
for k in sorted(changed):
 if N[k]==N1[k]:continue
 assert N[k]==N0[k] and n.count(N0[k])==1
 n=n.replace(N0[k],N1[k],1);ops.append((N0[k],N1[k]))
for k in sorted(added,key=int):
 if k in N:
  assert N[k]==N1[k];continue
 assert d.count(b'<w:footnoteReference w:id="'+k+b'"')==1,k
 n=n.replace(b'</w:footnotes>',N1[k]+b'</w:footnotes>',1);ops.append((b'',N1[k]))
back=d
for name,old,new in reversed(applied):assert back.count(new)==1;back=back.replace(new,old,1)
assert back==dorig
back=n
for old,new in reversed(ops):assert back.count(new)==1;back=back.replace(new,old,1)
assert back==norig
assert ec(d)==ec(d1) and av(d)==av(d1)
Nfinal=notes(n);assert all(Nfinal[k]==N1[k]for k in added|changed)
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out,'w')as o:
 o.comment=z.comment
 for i in z.infolist():o.writestr(copy.copy(i),d if i.filename=='word/document.xml'else n if i.filename=='word/footnotes.xml'else z.read(i.filename))
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out)as o:
 assert set(i for i in z.namelist()if z.read(i)!=o.read(i))<={'word/document.xml','word/footnotes.xml'}
 for member in ['word/document.xml','word/footnotes.xml']:
  with o.open(member)as f:
   for _,elem in E.iterparse(f,events=('end',),huge_tree=True):elem.clear()
print(json.dumps({'input_sha':S(host.read_bytes()),'output_sha':S(out.read_bytes()),'changed_scopes':[x[0]for x in applied],'already_present':skipped,'note_ops':len(ops),'inverse_exact':True,'non_scope_archive_members_exact':True,'note_ownership_exact':True},indent=2))
