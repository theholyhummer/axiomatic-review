from pathlib import Path
import json,zipfile,hashlib,re,copy,gzip,base64,sys,collections
P=Path(__file__).parent/'reports';S=lambda b:hashlib.sha256(b).hexdigest(); B=lambda s:s.encode(); J=lambda n:json.loads((P/n).read_text()); H=Path(sys.argv[1]); O=Path(sys.argv[2]);
assert S(H.read_bytes())=='7cebedcf189c553732e6f612e5a10c46f7c7737bd7ae4ef1244dc0bc58150a2d';
with zipfile.ZipFile(H) as z:d=z.read('word/document.xml'); n=z.read('word/footnotes.xml')
D0,N0=d,n; changes=[]; held=[]
def para(x,a):
 m=list(re.finditer(rb'<w:p(?=\s)[^>]*w14:paraId="'+B(a)+rb'"[^>]*>.*?</w:p>',x,re.S));assert len(m)==1,(a,len(m));return m[0]
def reem(p):
 if b'<w:pStyle w:val="Heading3"' not in p:return p
 def f(m):
  t=m.group(); attrs=dict(re.findall(rb'(w:[A-Za-z]+)="([^"]*)"',t));
  # Root direct Heading3 properties normalized to Reem Kufi in canonical order.
  if all(k in attrs for k in [b'w:ascii',b'w:hAnsi',b'w:eastAsia',b'w:cs']):
   rem={k:v for k,v in attrs.items() if k not in (b'w:ascii',b'w:hAnsi',b'w:eastAsia',b'w:cs')};return b'<w:rFonts'+b''.join(b' '+k+b'="'+v+b'"' for k,v in rem.items())+b' w:ascii="Reem Kufi" w:hAnsi="Reem Kufi" w:eastAsia="Reem Kufi" w:cs="Reem Kufi"/>'
  return t
 return re.sub(rb'<w:rFonts\b[^>]*/>',f,p)
def reem_fragment(x):return re.sub(rb'<w:p(?:\s[^>]*)?>.*?</w:p>',lambda m:reem(m.group()),x,flags=re.S)
def replace(r,label,part='d',norm=False):
 global d,n
 x=d if part=='d'else n;old=B(r['old_xml']);new=B(r['new_xml']);
 if x.count(old)!=1 and norm:old=reem_fragment(old);new=reem_fragment(new)
 if x.count(old)!=1:raise ValueError((label,r.get('anchor'),x.count(old),S(old)))
 at=x.index(old);y=x[:at]+new+x[at+len(old):];changes.append({'label':label,'anchor':r.get('anchor'), 'part':part,'old_sha':S(old),'new_sha':S(new)})
 if part=='d':d=y
 else:n=y
def insert(r,label):
 global d
 x=para(d,r['after']);y=para(d,r['before']);gap=d[x.end():y.start()];assert S(gap)==r.get('old_gap_sha',r.get('gap_sha')),(label,r['after'],S(gap));a=B(r.get('inserted_xml',r.get('xml')));assert S(a)==r.get('inserted_sha',r.get('sha'));ids=re.findall(rb'w14:paraId="([0-9A-F]+)"',a);assert all(d.count(b'w14:paraId="'+i+b'"')==0 for i in ids);d=d[:y.start()]+a+d[y.start():];changes.append({'label':label,'anchor':r['before'],'part':'d','inserted_ids':[i.decode() for i in ids],'new_sha':S(a)})
def newnote(r,label):
 global n
 a=B(r['xml']);i=B(str(r['id'])); assert n.count(b'<w:footnote w:id="'+i+b'"')==0; ids=re.findall(rb'w14:paraId="([0-9A-F]+)"',a);assert all((d+n).count(b'w14:paraId="'+v+b'"')==0 for v in ids);assert d.count(b'<w:footnoteReference w:id="'+i+b'"')==1;n=n.replace(b'</w:footnotes>',a+b'</w:footnotes>',1);changes.append({'label':label,'part':'n','note_id':r['id'],'new_sha':S(a)})
for section,parts in [('e2',4),('e3',5)]:
 for k in range(2,parts):
  for r in J(f'{section}-group-native-report-part{k:02}.json')['rows']:replace(r,section+' rows')
 for r in J(f'{section}-group-native-report-part{parts:02}.json')['insertions']:insert(r,section+' insertion')
 a=J(f'{section}-group-native-report-part01.json');replace(a['old_note'],section+' old note','n');
 for r in a.get('new_notes',[]):newnote(r,section+' note')
 for k in range(2,5):
  for r in J(f'{section}-fitch-native-report-part{k:02}.json')['scope']:replace(r,section+' fitch',norm=True)
 if section=='e2':
  for r in J('e2-fitch-layout-native-report.json')['rows']:replace(r,'e2 layout',norm=True)
 print(section,'done',len(changes),flush=True)
a=J('e4-group-native-report.json')
for r in a['rows']:replace(r,'e4 rows')
insert(a['insertion'],'e4 insertion')
for r in a['new_notes']:newnote(r,'e4 note')
print('e4 done',len(changes),flush=True)
C=json.loads(gzip.decompress(base64.b64decode(''.join(q.read_text().strip()for q in sorted(P.glob('c3-native-dedup-report*'))))))
for j,r in enumerate(C['rows']+C['external_rows']):
 replace(r,'c3 rows',norm=True)
 if j%50==0:print('c3 rows',j,flush=True)
R=gzip.decompress(base64.b64decode(C['duplicate']['removed_gzip_base64']));assert S(R)==C['duplicate']['removed_sha'];assert d.count(R)==1;d=d.replace(R,b'',1);changes.append({'label':'c3 duplicate table','old_sha':S(R),'part':'d'})
replace(C['old_note54'],'c3 note54','n')
for r in C['new_notes']:newnote(r,'c3 note')
A=json.loads(gzip.decompress(base64.b64decode(J('c3-native-fitch-report-pack.json')['full_report_gzip_b64']))); old=gzip.decompress(base64.b64decode(A['old_fragment_gzip_b64']));new=gzip.decompress(base64.b64decode(A['new_fragment_gzip_b64']));assert S(old)==A['fragment_old_sha']and S(new)==A['fragment_new_sha'];old=reem_fragment(old);new=reem_fragment(new)
if d.count(old)!=1:
 # Diagnose exact fragment mismatch; stop rather than clobber root changes.
 x=para(d,'1C22D1CB');y=para(d,'673FF2CC');c=d[x.start():y.end()];print('C3 fragment actual/expected',len(c),len(old),S(c),S(old));(O.parent/'c3-fragment-mismatch-actual.xml').write_bytes(c);(O.parent/'c3-fragment-mismatch-expected.xml').write_bytes(old);raise ValueError('C3 fragment source lock failed')
d=d.replace(old,new,1);changes.append({'label':'c3 fitch','old_sha':S(old),'new_sha':S(new),'part':'d'});print('c3 done',len(changes),flush=True)
for name in ['e1-eleven-broad-native-report.json','e5-five-broad-native-report.json']:
 a=J(name)
 for r in a['rows']:replace(r,name,norm=True)
 if a.get('new_note'):newnote(a['new_note'],name)
 print(name,'done',len(changes),flush=True)
# Preserve every byte outside actual scopes: extract raw before and after block from first contradiction heading to before next chapter.
first='421FE9E6'; last='7E455330'
lo0=para(D0,first).start();hi0=para(D0,last).start(); lo=para(d,first).start();hi=para(d,last).start();assert D0[:lo0]==d[:lo] and D0[hi0:]==d[hi:];oldscope=D0[lo0:hi0];newscope=d[lo:hi]
# Verify exact reversal by substitution of anchored block + footnotes.
assert d.replace(newscope,oldscope,1)==D0
with zipfile.ZipFile(H)as z,zipfile.ZipFile(O,'w')as out:
 out.comment=z.comment
 for i in z.infolist():out.writestr(copy.copy(i),d if i.filename=='word/document.xml'else n if i.filename=='word/footnotes.xml'else z.read(i.filename))
with zipfile.ZipFile(H)as z,zipfile.ZipFile(O)as out:
 assert [i for i in z.namelist()if z.read(i)!=out.read(i)]==['word/document.xml','word/footnotes.xml'];
 # Important: candidate namespace parse and IDs uniqueness for newly inserted nodes.
 from lxml import etree as ET
 ET.fromstring(d);ET.fromstring(n)
 for i in [7201,7301,7302,7303,7304,7305,7306,7307,7401,7501,7502,7503,7504]:assert n.count(f'<w:footnote w:id="{i}"'.encode())==1 and d.count(f'<w:footnoteReference w:id="{i}"'.encode())==1
P=O.parent
for name,b in [('scope-before.xml',oldscope),('scope-after.xml',newscope),('notes-before.xml',N0),('notes-after.xml',n)]: (P/name).write_bytes(b)
M={'source_sha256':S(H.read_bytes()),'candidate_sha256':S(O.read_bytes()),'before_scope_sha256':S(oldscope),'after_scope_sha256':S(newscope),'before_notes_sha256':S(N0),'after_notes_sha256':S(n),'operations':changes,'outside_exact':True,'inverse_xml_exact':True,'changed_zip_entries':['word/document.xml','word/footnotes.xml'],'original_notes_and_new_note_id_checks':True};(P/'replay-prior-report.json').write_text(json.dumps(M,ensure_ascii=False,indent=2));print('final',M['candidate_sha256'],len(changes),flush=True)
