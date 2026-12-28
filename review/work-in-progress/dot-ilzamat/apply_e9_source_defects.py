from pathlib import Path
import re,json,zipfile,html,copy,hashlib,sys
P=Path(__file__).parent;S=lambda b:hashlib.sha256(b).hexdigest()
host,out=map(Path,sys.argv[1:]);base=P/'candidate-74907291-EC-authorial-prophecy.docx'
spec=json.loads((P/'e9-source-defects-two-drafts.json').read_text())
d0=zipfile.ZipFile(host).read('word/document.xml');orig=zipfile.ZipFile(base).read('word/document.xml');d=d0
def a(x,k):
 hits=list(re.finditer(rb'<w:p(?=\s)[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',x,re.S));assert len(hits)==1
 return hits[0].group()
def txt(p):return html.unescape(b''.join(re.findall(rb'<w:t(?:\s[^>]*)?(?<!/)>(.*?)</w:t>',p,re.S)).decode())
ops=[];models=[]
for k,(first,second) in spec.items():
 old=a(d,k); assert old==a(orig,k)
 runs=list(re.finditer(rb'(<w:t(?:\s[^>]*)?(?<!/)>)(.*?)(</w:t>)',old,re.S))
 assert not re.search(rb'<w:(?:commentRange|drawing|object|fldChar)',old)
 assert (k=='76EE0121' and b'<w:footnoteReference w:id="68"/>' in old) or b'<w:footnoteReference'not in old
 if k=='10A0F371':
  assert len(runs)==3
  new=old
  for j,m in reversed(list(enumerate(runs))):
   if j==0:continue
   new=new[:m.start(2)]+(html.escape(second[4:],quote=False).encode()if j==1 else b'')+new[m.end(2):]
 else:
  assert len(runs)==1
  m=runs[0];new=old[:m.start(2)]+html.escape(second,quote=False).encode()+old[m.end(2):]
 assert txt(new)==second and d.count(old)==1
 d=d.replace(old,new,1)
 ops.append({'anchor':k,'old_xml':old.decode(),'new_xml':new.decode(),'before_sha':S(old),'after_sha':S(new),'before':txt(old),'first':first,'after':second})
 for version,t in [('before',txt(old)),('first',first),('final',second)]:models.append({'anchor':k,'version':version,'text':t})
back=d
for x in reversed(ops):back=back.replace(x['new_xml'].encode(),x['old_xml'].encode(),1)
assert back==d0
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out,'w')as o:
 for i in z.infolist():o.writestr(copy.copy(i),d if i.filename=='word/document.xml'else z.read(i.filename))
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out)as o:assert [i for i in z.namelist()if z.read(i)!=o.read(i)]==['word/document.xml']
r={'input_sha':S(host.read_bytes()),'output_sha':S(out.read_bytes()),'ops':ops,'exact_reverse':True,'note':'Countermodels to entailment only; original universal E7 knowledge target held, no claim of factual existence or metaphysical regress.'}
(P/'e9-source-defects-native-report.json').write_text(json.dumps(r,ensure_ascii=False,indent=2));(P/'e9-source-defects-model-input.json').write_text(json.dumps(models,ensure_ascii=False,indent=2))
print(r['output_sha'],len(ops),len(models),flush=True)
