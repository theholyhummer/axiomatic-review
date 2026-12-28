from pathlib import Path
import re,json,zipfile,html,copy,hashlib,sys
P=Path(__file__).parent;S=lambda b:hashlib.sha256(b).hexdigest()
base=P/'candidate-74907291-EC-final-local-satire.docx';host,out=map(Path,sys.argv[1:])
spec=json.loads((P/'e11-authorial-target-two-drafts.json').read_text())
d0=zipfile.ZipFile(host).read('word/document.xml');orig=zipfile.ZipFile(base).read('word/document.xml');d=d0
assert S(base.read_bytes())==spec['before_host']
def a(x,k):
 hits=list(re.finditer(rb'<w:p(?=\s)[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',x,re.S))
 assert len(hits)==1,(k,len(hits));return hits[0]
def txt(p):return html.unescape(b''.join(re.findall(rb'<w:t(?:\s[^>]*)?(?<!/)>(.*?)</w:t>',p,re.S)).decode())
def scope(d):
 return d[a(d,'2C08CFE5').start():a(d,'748D3EAD').start()]
assert scope(d0)==scope(orig),'E11 source scope changed'
def change(p,new,k):
 runs=list(re.finditer(rb'(<w:t(?:\s[^>]*)?(?<!/)>)(.*?)(</w:t>)',p,re.S))
 assert len(runs)==1 or (k in ['52B637B1','0AB4931C'] and len(runs)==3),(k,len(runs))
 assert not re.findall(rb'<w:(?:commentRange|drawing|object|fldChar)',p),k
 assert (k=='76EE0141' and b'<w:footnoteReference w:id="70"/>' in p) or b'<w:footnoteReference' not in p
 q=p
 for j,m in reversed(list(enumerate(runs))):
  q=q[:m.start(2)]+(html.escape(new,quote=False).encode()if j==0 else b'')+q[m.end(2):]
 return q
patch=[];rows=[];models=[]
for k,new in spec['second_draft'].items():
 old=a(d,k).group();before=txt(old);assert before!=new
 first=spec['first_draft'][k]
 q=change(old,new,k);assert d.count(old)==1;d=d.replace(old,q,1)
 patch.append((old,q));rows.append({'anchor':k,'before':before,'first':first,'after':new,'old_xml':old.decode(),'new_xml':q.decode(),'before_sha':S(old),'after_sha':S(q)})
 for phase,text in [('before',before),('first',first)]:models.append({'anchor':k,'version':phase,'text':text})
ins=spec['insertion'];a0=a(d,ins['after']);a1=a(d,ins['before']);assert a0.end()==a1.start(),(a0.end(),a1.start())
assert b'w14:paraId="'+ins['id'].encode()+b'"'not in d
q=change(a0.group(),ins['second_draft'],ins['after'])
q=q.replace(b'w14:paraId="'+ins['after'].encode()+b'"',b'w14:paraId="'+ins['id'].encode()+b'"',1)
q=re.sub(rb'w14:textId="[^"]+"',b'w14:textId="7EE11121"',q,count=1)
assert b'w14:textId="7EE11121"'not in d
d=d[:a1.start()]+q+d[a1.start():];models.append({'anchor':ins['id'],'version':'first','text':ins['first_draft']})
back=d.replace(q,b'',1)
for p,r in reversed(patch):assert back.count(r)==1;back=back.replace(r,p,1)
assert back==d0
s0=scope(d0);s1=scope(d)
assert d0.replace(s0,s1,1)==d and d.replace(s1,s0,1)==d0
# Every existing nonblank actual E11 row and new row, not only changed subset.
inventory=[]
for m in re.finditer(rb'<w:p(?=\s|>)[^>]*>.*?</w:p>',s1,re.S):
 p=m.group();t=txt(p).strip()
 if not t:continue
 k=re.search(rb'w14:paraId="([A-F0-9]+)"',p[:p.index(b'>')]);assert k is not None
 k=k.group(1).decode();inventory.append({'anchor':k,'text':t,'status':'revised'if k in spec['second_draft']else 'new'if k==ins['id']else 'unchanged in current author-target pass'})
 models.append({'anchor':k,'version':'final','text':t})
assert len(inventory)==365,len(inventory)
# No displaced original row; new definition only.
ids0={m.group(1).decode()for m in re.finditer(rb'w14:paraId="([A-F0-9]+)"',s0)}
ids1={m.group(1).decode()for m in re.finditer(rb'w14:paraId="([A-F0-9]+)"',s1)}
assert ids1-ids0=={ins['id']} and not ids0-ids1
# Every local m5 reference accounted for: no claim that no cause violates the revised lemma.
for row in inventory:
 if row['anchor']!='5472708D' and re.search(r'م5(?=\W|$)',row['text']):
  assert 'يخالف م5'not in row['text'],row
# actual title restored. note there is an old TOC cached field elsewhere; final indexing owned by root.
assert txt(a(d,'1F03E3AC').group())=='في نفي المعجزة من حيث هي.'
assert all('من غير جسر مستقل'not in x['text']and 'يحتاج دليلا مستقلا'not in x['text']for x in inventory)
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out,'w')as o:
 o.comment=z.comment
 for i in z.infolist():o.writestr(copy.copy(i),d if i.filename=='word/document.xml'else z.read(i.filename))
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out)as o:assert [i for i in z.namelist()if z.read(i)!=o.read(i)]==['word/document.xml']
report={'input_sha':S(host.read_bytes()),'output_sha':S(out.read_bytes()),'scope_before_sha':S(s0),'scope_after_sha':S(s1),'changed_rows':len(rows),'new_id':ins['id'],'insertion_xml':q.decode(),'all_nonblank_final_rows':len(inventory),'exact_reverse':True,'other_zip_members_exact':True,'rows':rows,'inventory':inventory}
(P/'e11-authorial-native-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));(P/'e11-authorial-model-input.json').write_text(json.dumps(models,ensure_ascii=False,indent=2));print('E11 authorial candidate',report['output_sha'],'changed',len(rows),'all',len(inventory),'models',len(models),flush=True)
