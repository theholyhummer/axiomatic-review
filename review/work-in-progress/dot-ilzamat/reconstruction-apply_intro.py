from pathlib import Path
import re,zipfile,copy,html,json,hashlib,sys
from lxml import etree as ET
P=Path(__file__).parent;S=lambda b:hashlib.sha256(b).hexdigest()
spec=json.loads((P/'avicenna-intro.json').read_text())
host=Path(sys.argv[1]); out=Path(sys.argv[2])
d0=zipfile.ZipFile(host).read('word/document.xml')
def para(d,a):
 hits=list(re.finditer(rb'<w:p(?=\s)[^>]*w14:paraId="'+a.encode()+rb'"[^>]*>.*?</w:p>',d,re.S))
 assert len(hits)==1,(a,len(hits));return hits[0]
a=para(d0,spec['anchor']);n=para(d0,spec['before_next']);assert a.end()<=n.start()
gap=d0[a.end():n.start()]; assert gap.strip()==b'',gap[:100]
old=a.group();assert not re.findall(rb'<w:(?:bookmark|footnoteReference|commentRange|drawing|object)',old)
t=list(re.finditer(rb'(<w:t(?:\s[^>]*)?(?<!/)>)(.*?)(</w:t>)',old,re.S));assert len(t)==1
t=t[0];before=html.unescape(t.group(2).decode())
assert before.startswith('ومن معاني فلسفة المشائين الإسلامية') and before.endswith('وهذا ما أعتبره في الواسطة حيث تستعمل في تفسير الصدور لصيانة مبدأ متقدم.')
def repl(text):
 return old[:t.start(2)]+html.escape(text,quote=False).encode()+old[t.end(2):]
paragraphs=[repl(spec['second_draft'][0])]
for j,(id,text)in enumerate(zip(spec['new_paragraph_ids'],spec['second_draft'][1:]),1):
 assert (b'w14:paraId="'+id.encode()+b'"') not in d0
 b=repl(text);b=b.replace(b'w14:paraId="7676FC2C"',b'w14:paraId="'+id.encode()+b'"',1)
 textid=f'7EDC29{j:02d}'.encode();assert b'w14:textId="'+textid+b'"' not in d0
 b=re.sub(rb'w14:textId="[^"]+"',b'w14:textId="'+textid+b'"',b,count=1);paragraphs.append(b)
new=b''.join(paragraphs)
d=d0[:a.start()]+new+d0[a.end():]
assert d.replace(new,old,1)==d0 and d.count(new)==1
with zipfile.ZipFile(host) as z,zipfile.ZipFile(out,'w') as o:
 o.comment=z.comment
 for i in z.infolist():o.writestr(copy.copy(i),d if i.filename=='word/document.xml' else z.read(i.filename))
with zipfile.ZipFile(host) as z,zipfile.ZipFile(out) as o:
 assert [i for i in z.namelist()if z.read(i)!=o.read(i)]==['word/document.xml']
# XML parse streaming to spare memory and native exact text verification by paragraph fragment.
with zipfile.ZipFile(out) as z, z.open('word/document.xml') as f:
 for _,elem in ET.iterparse(f,events=('end',),huge_tree=True):
  elem.clear()
for row,id in zip(spec['second_draft'],[spec['anchor']]+spec['new_paragraph_ids']):
 q=para(d,id);t=html.unescape(b''.join(re.findall(rb'<w:t(?:\s[^>]*)?(?<!/)>(.*?)</w:t>',q.group(),re.S)).decode());assert t==row
report={'source_sha256':S(host.read_bytes()),'candidate_sha256':S(out.read_bytes()),'original_anchor':spec['anchor'],'new_ids':spec['new_paragraph_ids'],'before_text':before,'before_xml':old.decode(),'after_xml':new.decode(),'before_sha':S(old),'after_sha':S(new),'native_word_applied':True,'inverse_exact':True,'other_zip_members_exact':True,'footnotes_unchanged':True,'style_geometry_inherited_no_font_adjustment':True,'render_and_models_pending':True}
(P/'avicenna-native-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2))
print(report['candidate_sha256'],report['before_sha'],report['after_sha'],flush=True)
