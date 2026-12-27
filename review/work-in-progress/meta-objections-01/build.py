import re, hashlib, json, sys, copy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
dir=Path(__file__).resolve().parent; src=Path(sys.argv[1]); dst=Path(sys.argv[2]); version=sys.argv[3] if len(sys.argv)>3 else 'C'
N={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
w=lambda s:'{'+N['w']+'}'+s
w14=lambda s:'{'+N['w14']+'}'+s
q=lambda e,s:e.find('w:'+s,N)
clone=copy.deepcopy
z=ZipFile(src); doc=E.fromstring(z.read('word/document.xml')); notes=E.fromstring(z.read('word/footnotes.xml'))
body=q(doc,'body')
allids=set(doc.xpath('.//@w14:paraId',namespaces=N))|set(notes.xpath('.//@w14:paraId',namespaces=N))
index={p.get(w14('paraId')):p for p in doc.xpath('.//w:p[@w14:paraId]',namespaces=N)}
def fresh(k):
 a=hashlib.sha256(('META-OBJECTIONS-01:'+k).encode()).hexdigest()[:8].upper(); assert a not in allids,a;allids.add(a);return a
def para(role,txt,key):
 a={'H':'499152EC','HS':'499152EC','SH':'4AC7EA12','P':'4AD2C4C2','M':'726BA275','T':'5D409765','S':'4C53E96B','O':'4DDD7AA1','A':'7294C8C6'}[role]
 tmp=index[a]; p=E.Element(w('p')); p.set(w14('paraId'),fresh(key));p.set(w14('textId'),'77777777')
 pp=clone(q(tmp,'pPr'));p.append(pp)
 if role=='S' and q(pp,'pBdr') is not None:pp.remove(q(pp,'pBdr'))
 if role in ('H','HS','SH'):
  k=q(pp,'keepNext')
  if k is None:
   k=E.Element(w('keepNext')); ix=1 if q(pp,'pStyle') is not None else 0; pp.insert(ix,k)
  k.set(w('val'),'1')
 r=E.SubElement(p,w('r')); rr=q(tmp.findall('w:r',N)[-1],'rPr')
 if rr is not None:r.append(clone(rr))
 t=E.SubElement(r,w('t'));t.set('{http://www.w3.org/XML/1998/namespace}space','preserve');t.text=txt
 if role=='S' and 'وصورتها (س ∧ أ) ∨ (¬س ∧ ب)' in txt:
  lead, formula=txt.split('وصورتها ',1);t.text=lead;E.SubElement(r,w('br'));t2=E.SubElement(r,w('t'));t2.set('{http://www.w3.org/XML/1998/namespace}space','preserve');t2.text='وصورتها '+formula
 return p
nt=json.loads((dir/'notes.json').read_text()); fid=max(int(x.get(w('id'))) for x in notes.findall('w:footnote',N))+1
orig_note=notes.xpath('.//w:footnote[@w:id="1"]',namespaces=N)[0]
ref_template=doc.xpath('.//w:r[w:footnoteReference]',namespaces=N)[0]
footmap={}
def foot(p,k):
 global fid
 n=clone(orig_note); n.set(w('id'),str(fid)); np=q(n,'p'); np.set(w14('paraId'),fresh('note:'+k))
 t=np.xpath('.//w:t',namespaces=N)[-1];t.text=nt[k]; notes.append(n)
 r=clone(ref_template); r.xpath('./w:footnoteReference',namespaces=N)[0].set(w('id'),str(fid));p.append(r);footmap[k]=fid;fid+=1
def ancestors_table(p):
 while E.QName(p).localname!='tbl':p=p.getparent()
 return p
template=ancestors_table(index['79213FDE'])
# clone a one-rail native table row with exact source formatting. No native
# paragraph is moved. Fitch conclusion will be placed outside table.
def rail_block(ps,key):
 tbl=clone(template)
 for row in list(tbl.findall('w:tr',N)):tbl.remove(row)
 grid=q(tbl,'tblGrid')
 # The original uses three grid columns with gridSpan in 2-cell rows; reuse
 # those exact rows so widths/rails stay as author template.
 rows=template.findall('w:tr',N)
 for i,p in enumerate(ps):
  tr=clone(rows[0] if i==0 else rows[1]);cells=tr.findall('w:tc',N)
  for j,tc in enumerate(cells):
   for old in list(tc.findall('w:p',N)):
    if j==len(cells)-1:tc.remove(old)
    else:
     if old.get(w14('paraId')):old.set(w14('paraId'),fresh(f'{key}:cell:{i}:{j}'))
   if j==len(cells)-1:tc.append(p)
  tbl.append(tr)
 return tbl
added=[]; inserted_nodes=[]
def add(anchor,part,lines):
 target=index[anchor];assert target.getparent() is body
 section=0; block=None; blockkey=None
 for i,line in enumerate(lines,1):
  role,txt=line.split('|',1)
  refs=re.findall(r'\[(N\d+)\]',txt)
  txt=re.sub(r' ?\[N\d+\]','',txt).strip()
  if role=='H' and txt.startswith('القسم '):section+=1
  key=f'{part}:{i}'
  p=para(role,txt,key)
  for r in refs:foot(p,r)
  added.append({'key':key,'paraId':p.get(w14('paraId')),'role':role,'text':txt})
  # actual proof scopes: section II assumption 2→5 and 11→13; section I 
  # case-analysis branches in isolated rails; no false Fitch on narrative.
  num=int(re.match(r'\d+',txt).group()) if role=='S' and re.match(r'\d+',txt) else (int(txt.split()[0]) if role=='S' else 0)
  start_end={(2,2):5,(2,11):13}
  if section and (section,num) in start_end and role=='S':
   assert block is None
   block=[p];blockkey=key;end=start_end[(section,num)]
  elif block is not None:
   assert role=='S'
   block.append(p)
   if num==end:
    node=rail_block(block,blockkey);target.addprevious(node);inserted_nodes.append(node);block=None
  elif section==1 and role=='S' and num in (4,5):
   node=rail_block([p],key);target.addprevious(node);inserted_nodes.append(node)
  else:target.addprevious(p);inserted_nodes.append(p)
 assert block is None
add('50E75362','host',(dir/f'host-{version}.txt').read_text().splitlines())
add('4313AB85','signal',(dir/f'draft-{version}.txt').read_text().splitlines())
def xml(e):return E.tostring(e,encoding='UTF-8',xml_declaration=True,standalone=True)
# Preserve original nodes and byte-identical untouched ZIP members. Reversible
# by removing newly inserted nodes and notes; normalized original C14N must match.
before=E.fromstring(z.read('word/document.xml'))
beforen=E.fromstring(z.read('word/footnotes.xml'))
with ZipFile(dst,'w') as out:
 for zi in z.infolist():
  data=xml(doc) if zi.filename=='word/document.xml' else xml(notes) if zi.filename=='word/footnotes.xml' else z.read(zi.filename)
  out.writestr(clone(zi),data)
with ZipFile(dst) as out:
 for n in z.namelist():
  if n not in ('word/document.xml','word/footnotes.xml'):assert z.read(n)==out.read(n),n
 for node in inserted_nodes:node.getparent().remove(node)
 for n in list(notes.findall('w:footnote',N)):
  if int(n.get(w('id'))) in footmap.values():notes.remove(n)
 assert E.tostring(before,method='c14n')==E.tostring(doc,method='c14n')
 assert E.tostring(beforen,method='c14n')==E.tostring(notes,method='c14n')
report={'base_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'candidate_sha256':hashlib.sha256(dst.read_bytes()).hexdigest(),'new_paragraphs':added,'new_footnotes':footmap,'inserted_native_nodes':len(inserted_nodes),'original_content_canonical_inverse_exact':True,'untouched_zip_members_byte_exact':True}
(dir/'native-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2))
print(len(added),len(footmap),report['candidate_sha256'])
