from pathlib import Path
import zipfile,re,html,copy,json,hashlib,sys
host,out=map(Path,sys.argv[1:]);d=zipfile.ZipFile(host).read('word/document.xml')
a=list(re.finditer(rb'<w:p(?=\s)[^>]*w14:paraId="7EDC2803"[^>]*>.*?</w:p>',d,re.S));assert len(a)==1;a=a[0]
p=a.group();m=list(re.finditer(rb'(<w:t(?:\s[^>]*)?(?<!/)>)(.*?)(</w:t>)',p,re.S));assert len(m)==1;m=m[0]
old=html.unescape(m.group(2).decode());assert old.startswith('ويعجبني من بعض المشتغلين بخصومة السوفسطائية') and old.endswith('إذ يحصل له بكل اعتراض موجود زائد.')
new='وهو لأمر ظريف عندنا؛ فبعض من يتعاطى الفلسفة يسمي صاحب المذهب المخالف سوفسطائيا، فإذا وقعت له هذه المشكلة في مذهبه أجاب عنها بزيادة موجود، وقد عادت فيه بعينها. فكأن السائل عن سبب الكثرة أعانه على تكثير الموجودات.'
q=p[:m.start(2)]+html.escape(new,quote=False).encode()+p[m.end(2):];x=d[:a.start()]+q+d[a.end():];assert x.replace(q,p,1)==d
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out,'w')as o:
 o.comment=z.comment
 for i in z.infolist():o.writestr(copy.copy(i),x if i.filename=='word/document.xml'else z.read(i.filename))
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out)as o:assert [i for i in z.namelist()if z.read(i)!=o.read(i)]==['word/document.xml']
S=lambda b:hashlib.sha256(b).hexdigest()
P=Path(__file__).parent
report={'anchor':'7EDC2803','before':old,'after':new,'old_xml':p.decode(),'new_xml':q.decode(),'source_sha':S(host.read_bytes()),'output_sha':S(out.read_bytes()),'inverse':True}
(P/'satire-overlay-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));(P/'satire-model-input.json').write_text(json.dumps([{'anchor':'7EDC2803','version':'final','text':new}],ensure_ascii=False));print(report['output_sha'])
