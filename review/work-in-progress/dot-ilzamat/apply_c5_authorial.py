from pathlib import Path
import re,json,zipfile,html,copy,hashlib,sys
P=Path(__file__).parent;S=lambda b:hashlib.sha256(b).hexdigest()
host,out=map(Path,sys.argv[1:]);base=P/'candidate-74907291-EC-authorial-prophecy-source-fixed.docx'
spec=json.loads((P/'c5-individual-two-drafts.json').read_text())
d0=zipfile.ZipFile(host).read('word/document.xml');orig=zipfile.ZipFile(base).read('word/document.xml')
def a(x,k):
 needle=b'w14:paraId="'+k.encode()+b'"'
 p=x.find(needle);assert p>=0 and x.find(needle,p+1)==-1,k
 a=x.rfind(b'<w:p ',0,p);b=x.find(b'</w:p>',p)+6
 assert a>=0 and b>p and b'w14:paraId="'+k.encode()+b'"' in x[a:x.index(b'>',a)+1]
 return a,b,x[a:b]
def txt(p):return html.unescape(b''.join(re.findall(rb'<w:t(?:\s[^>]*)?(?<!/)>(.*?)</w:t>',p,re.S)).decode())
ops=[];models=[];patch=[]
for k,(first,second) in spec.items():
 start,end,old=a(d0,k);assert old==a(orig,k)[2],k
 runs=list(re.finditer(rb'(<w:t(?:\s[^>]*)?(?<!/)>)(.*?)(</w:t>)',old,re.S))
 assert not re.search(rb'<w:(?:commentRange|drawing|object|fldChar)',old),k
 assert (k=='76EE0061' and b'<w:footnoteReference w:id="56"/>' in old) or b'<w:footnoteReference'not in old,k
 assert len(runs)>=1
 new=old
 for j,m in reversed(list(enumerate(runs))):
  new=new[:m.start(2)]+(html.escape(second,quote=False).encode()if j==0 else b'')+new[m.end(2):]
 assert txt(new)==second and txt(old)!=second,k
 patch.append((start,end,old,new))
 ops.append({'anchor':k,'old_xml':old.decode(),'new_xml':new.decode(),'before_sha':S(old),'after_sha':S(new),'before':txt(old),'first':first,'after':second})
 for version,t in [('before',txt(old)),('first',first),('final',second)]:models.append({'anchor':k,'version':version,'text':t})
# Rebuild with disjoint raw replacements, then exact reverse proof.
d=d0
for start,end,old,new in sorted(patch,reverse=True):assert d[start:end]==old;d=d[:start]+new+d[end:]
back=d
for x in reversed(ops):
 q=x['new_xml'].encode();assert back.count(q)==1
 back=back.replace(q,x['old_xml'].encode(),1)
assert back==d0
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out,'w')as o:
 for i in z.infolist():o.writestr(copy.copy(i),d if i.filename=='word/document.xml'else z.read(i.filename))
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out)as o:assert [i for i in z.namelist()if z.read(i)!=o.read(i)]==['word/document.xml']
r={'input_sha':S(host.read_bytes()),'output_sha':S(out.read_bytes()),'ops':ops,'exact_reverse':True,'note':'Original title target retained; actual contradiction is universal external predecessor and well-foundedness. No unconditional general denial of individual sufficient cause established. Exact original subtitle 0DE4F8E0 preserved. Every templated objection individually reconsidered; no change to prior 51–52/69–71 source role repair.'}
(P/'c5-authorial-native-report.json').write_text(json.dumps(r,ensure_ascii=False,indent=2));(P/'c5-authorial-model-input.json').write_text(json.dumps(models,ensure_ascii=False,indent=2))
print(r['output_sha'],len(ops),len(models),flush=True)
