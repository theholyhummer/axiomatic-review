from zipfile import ZipFile
from pathlib import Path
import re,copy,hashlib,json,html
from lxml import etree as E
p=Path('w36-42-global');src=p/'w37-comparative-native-NOT-RELEASE.docx';out=p/'w37-visual-corrected-NOT-RELEASE.docx';z=ZipFile(src);x=z.read('word/document.xml');sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src.read_bytes())=='8e11f9cc33bffafca9316059890aa00f6501ec85ed7196c765f40b66f9d2f82e'
def para(data,id):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>.*?</w:p>',data,re.S);assert m,id;return m
a=json.load(open(p/'w37-all-exact.json'));y=x;changes=[]
for r in a[230:242]:
 id=r['id'];m=para(y,id);old=m.group();new=re.sub(rb'<w:pBdr><w:right [^>]*/></w:pBdr>',b'',old);assert old!=new
 y=y[:m.start()]+new+y[m.end():];changes.append((old,new))
# Alter native VML diagram, never rasterize or move its source-table cell.
s=para(y,'7AF70045').start();e=para(y,'7AF70055').start();old=y[s:e];new=old
rects=['w37apparent','w37manifest','w37noentity','w37cause','w37warrant']
for i in rects:
 patt=rb'<v:rect id="'+i.encode()+rb'"[^>]*/>';m=re.search(patt,new);assert m
 q=m.group();n=q.replace(b'stroked="t"',b'stroked="f"').replace(b'filled="t"',b'filled="f"');assert q!=n;new=new.replace(q,n,1)
# Connect from the relation line to the common note, and branch below the note
# into the two independent explanatory roles, leaving gaps around all text.
line=re.search(rb'<v:line id="w37relationline".*?</v:line>',new,re.S).group()
def make(id,a,b):return b'<v:line id="'+id.encode()+b'" style="position:absolute" from="'+a.encode()+b'" to="'+b.encode()+b'" strokecolor="#000000" strokeweight="0.7pt"><v:stroke/></v:line>'
more=b''.join([make('w37stem','146,37','146,63'),make('w37branchStem','146,91','146,108'),make('w37branchHoriz','73,108','219,108'),make('w37causeStem','73,108','73,124'),make('w37warrantStem','219,108','219,124')])
assert all(i.encode() not in y for i in ['w37stem','w37branchStem','w37branchHoriz','w37causeStem','w37warrantStem'])
new=new.replace(line,line+more,1)
assert re.findall(rb'<w:t(?:\s[^>]*?)?>(.*?)</w:t>',old,re.S)==re.findall(rb'<w:t(?:\s[^>]*?)?>(.*?)</w:t>',new,re.S)
y=y[:s]+new+y[e:];changes.append((old,new))
# Remove comma at beginning of second run (visual bidi would force it after the number).
s=para(y,'7A37E008').end();# figure before caption; anchor preceding new insertion from comparative proof last row
# The source table lies immediately ahead of native diagram, just before 7AF70045.
e=para(y,'7AF70045').start();before=y[s:e]
# Restrict to final 12KiB ahead of figure anchor; exact runs
s0=e-min(12000,e-s);old=y[s0:e];new=old
for n in ['٦١','١١٨','١٣٠','٣٩']:
 q=('<w:t>، '+n+'</w:t>').encode()
 # actual run can carry an xml:space property
 patt=rb'(<w:t(?:\s[^>]*?)?>)'+('، '+n).encode()+rb'(</w:t>)'
 matches=list(re.finditer(patt,new));assert len(matches)==1,(n,len(matches))
 m=matches[0];new=new[:m.start()]+m[1]+n.encode()+m[2]+new[m.end():]
y=y[:s0]+new+y[e:];changes.append((old,new))
back=y
for old,new in reversed(changes):
 assert back.count(new)==1;back=back.replace(new,old,1)
assert back==x
E.fromstring(y)
for n in z.namelist():
 if n.endswith(('.xml','.rels')) and n!='word/document.xml':E.fromstring(z.read(n))
with ZipFile(out,'w') as w:
 w.comment=z.comment
 for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
with ZipFile(out) as w:assert w.testzip() is None and all(w.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
r={'base_sha256':sha(src.read_bytes()),'candidate_sha256':sha(out.read_bytes()),'summary_rails_removed':12,'figure_native_box_outlines_removed':len(rects),'native_tree_connectors_added':5,'figure_table_punctuation_only':4,'figure_labels_geometry_unchanged':True,'inverse_document_xml_byte_exact':True,'strict_all_xml_wellformed':True,'other_parts_exact':True,'visual':'re-render pending'}
(p/'w37-visual-correction-report.json').write_text(json.dumps(r,indent=2));print(r)
