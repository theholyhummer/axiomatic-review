from pathlib import Path
import re,json,html,copy,zipfile,hashlib
P=Path(__file__).parent;S=lambda b:hashlib.sha256(b).hexdigest()
host=P/'candidate-550ad-plus-EC-C5-Avicenna-E13.docx';out=P/'candidate-550ad-plus-EC-final-local.docx'
d0=zipfile.ZipFile(host).read('word/document.xml');d=d0
spec=json.loads((P/'later-patch.json').read_text())
def a(x,k):
 r=list(re.finditer(rb'<w:p(?=\s)[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',x,re.S));assert len(r)==1,(k,len(r));return r[0]
def txt(p):return html.unescape(b''.join(re.findall(rb'<w:t(?:\s[^>]*)?(?<!/)>(.*?)</w:t>',p,re.S)).decode())
patch=[];ledger=[];inp=[]
for k,v in spec['replacements'].items():
 m=a(d,k);p=m.group();t=list(re.finditer(rb'(<w:t(?:\s[^>]*)?(?<!/)>)(.*?)(</w:t>)',p,re.S));assert len(t)==1 or (k=='5AA9F579' and len(t)==3),k
 old=txt(p);new=v;assert old!=new
 q=p
 for j,z in reversed(list(enumerate(t))):
  q=q[:z.start(2)]+(html.escape(new,quote=False).encode() if j==0 else b'')+q[z.end(2):]
 d=d[:m.start()]+q+d[m.end():];patch.append((p,q))
 ledger.append({'anchor':k,'before':old,'after':new,'before_xml':p.decode(),'after_xml':q.decode(),'before_sha':S(p),'after_sha':S(q)})
 inp.extend([{'anchor':k,'version':'before','text':old},{'anchor':k,'version':'after','text':new}])
inv=d
for p,q in reversed(patch):assert inv.count(q)==1;inv=inv.replace(q,p,1)
assert inv==d0
scope=d[a(d,'0B68DD20').start():a(d,'7D19EC85').start()]
res=[]
for m in re.finditer(rb'<w:p(?=\s|>)[^>]*>.*?</w:p>',scope,re.S):
 t=txt(m.group()).strip()
 if re.match(r'^\d+',t) and ('بالاستناد الى القسم الرابع اعتراض' in t or 'والقسم الرابع اعتراض' in t):res.append(t)
assert not res,res
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out,'w')as o:
 o.comment=z.comment
 for i in z.infolist():o.writestr(copy.copy(i),d if i.filename=='word/document.xml'else z.read(i.filename))
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out)as o:assert [i for i in z.namelist()if z.read(i)!=o.read(i)]==['word/document.xml']
for q in ledger:assert txt(a(d,q['anchor']).group())==q['after']
report={'source_sha256':S(host.read_bytes()),'candidate_sha256':S(out.read_bytes()),'changed_rows':len(ledger),'inverse_exact':True,'other_archive_members_exact':True,'zero_C5_numbered_objection_citations':True,'ledger':ledger}
(P/'later-native-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));(P/'later-model-input.json').write_text(json.dumps(inp,ensure_ascii=False,indent=2));print('later candidate',report['candidate_sha256'],len(ledger),flush=True)
