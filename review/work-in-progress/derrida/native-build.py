from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
import re, html, json, hashlib, sys, copy
from xml.sax.saxutils import escape
P=Path('derrida-global')
src=Path('broad-recovery/broad-7a283dd2.docx')
sha=lambda x:hashlib.sha256(x).hexdigest()
assert sha(src.read_bytes())=='7a283dd2a3182342c1f9ded30f97a9d14ca5ce112cd966045d17e5f2d2df4018'
z=ZipFile(src); x=z.read('word/document.xml'); f=z.read('word/footnotes.xml')
allids=set(re.findall(rb'w14:paraId="([^"]+)"',x+f))
notes=json.loads((P/'footnotes.json').read_text())
footids={n:8100+int(n[1:]) for n in notes}
assert not any(re.search(rb'<w:footnote[^>]+w:id="'+str(i).encode()+rb'"', f) for i in footids.values())
def get(id):
 a=list(re.finditer(rb'<w:p\b[^>]*w14:paraId="'+id.encode()+rb'"[^>]*>.*?</w:p>',x,re.S));assert len(a)==1,(id,len(a));return a[0]
a=get('7AF70053'); b=get('5CAADBD4'); c=get('6E95B3F3'); d=get('00256040')
assert a.end()==b.start() and c.end()==d.start()
runs='<w:rPr><w:rFonts w:ascii="Lotus Light" w:hAnsi="Lotus Light" w:cs="Lotus Light" w:eastAsia="Lotus Light"/><w:b w:val="{B}"/><w:bCs w:val="{B}"/><w:sz w:val="{SZ}"/><w:szCs w:val="{SZ}"/><w:rtl w:val="1"/><w:lang w:val="ar-SA" w:bidi="ar-SA"/></w:rPr>'
records=[]
def par(kind,t,i,anchor=None,cell=False):
 id=anchor or f'D355{i:04X}';assert id.encode() not in allids;allids.add(id.encode())
 h=kind=='H'; ppr='<w:pPr>'+('<w:pStyle w:val="Heading3"/><w:keepNext/><w:keepLines/>' if h else '<w:pStyle w:val="Normal"/>')+'<w:bidi w:val="1"/><w:snapToGrid w:val="0"/><w:spacing w:before="'+('90' if h else '0')+'" w:after="'+('30' if h else '0')+'" w:line="280" w:lineRule="auto"/><w:ind w:left="0" w:right="0" w:firstLine="0"/><w:jc w:val="center"/><w:outlineLvl w:val="9"/></w:pPr>'
 rp=runs.format(B=1 if h else 0,SZ=30 if h else 28)
 bits=re.split(r'(\[\[F\d+\]\])',t)
 body=[]
 for bit in bits:
  if not bit:continue
  if re.fullmatch(r'\[\[F\d+\]\]',bit):
   n=bit[2:-2]; body.append(f'<w:r><w:rPr><w:rStyle w:val="FootnoteReference"/><w:vertAlign w:val="superscript"/><w:rtl w:val="1"/></w:rPr><w:footnoteReference w:id="{footids[n]}"/></w:r>')
  else: body.append(f'<w:r>{rp}<w:t xml:space="preserve">{escape(bit)}</w:t></w:r>')
 clean=re.sub(r'\[\[F\d+\]\]','',t)
 records.append({'anchor':id,'kind':kind,'text':clean,'sha256':sha(clean.encode()),'note_refs':re.findall(r'\[\[(F\d+)\]\]',t),'in_fitch':cell})
 return f'<w:p w14:paraId="{id}" w14:textId="77777777">{ppr}{"".join(body)}</w:p>'
nil='<w:top w:val="nil"/><w:left w:val="nil"/><w:bottom w:val="nil"/><w:right w:val="nil"/><w:insideH w:val="nil"/><w:insideV w:val="nil"/>'
empty='<w:p><w:pPr><w:spacing w:before="0" w:after="0" w:line="20" w:lineRule="exact"/><w:rPr><w:sz w:val="2"/><w:szCs w:val="2"/></w:rPr></w:pPr></w:p>'
def cell(w,content,rail=False,bottom=False,body=False):
 b=nil
 if rail:b=b.replace('<w:right w:val="nil"/>','<w:right w:val="single" w:sz="5" w:color="555555" w:space="0"/>')
 if bottom:b=b.replace('<w:bottom w:val="nil"/>','<w:bottom w:val="single" w:sz="5" w:color="555555" w:space="0"/>')
 return f'<w:tc><w:tcPr><w:tcW w:w="{w}" w:type="dxa"/><w:tcBorders>{b}</w:tcBorders><w:tcMar><w:top w:w="0" w:type="dxa"/><w:left w:w="0" w:type="dxa"/><w:bottom w:w="0" w:type="dxa"/><w:right w:w="{90 if body else 0}" w:type="dxa"/></w:tcMar><w:vAlign w:val="top"/></w:tcPr>{content}</w:tc>'
tables=[]
def table(rows,cap,depths,opens):
 m=max(depths); widths=[240]*m+[10466-240*m];r=[]
 for j,(k,t,i) in enumerate(rows):
  # one row per proof; rail scope at every active nesting depth; conclusion is outside rail
  dep=depths[j];opening=opens.get(j+1,0)
  cr=[cell(240,empty,rail=n<dep,bottom=opening>0 and opening<=n<dep) for n in range(m)]
  cr.append(cell(widths[-1],par(k,t,i,cell=True),bottom=bool(opening),body=True))
  r.append('<w:tr><w:trPr><w:cantSplit/></w:trPr>'+''.join(cr)+'</w:tr>')
 out='<w:tbl><w:tblPr><w:bidiVisual w:val="1"/><w:tblW w:w="10466" w:type="dxa"/><w:jc w:val="right"/><w:tblCellSpacing w:w="0" w:type="dxa"/><w:tblInd w:w="0" w:type="dxa"/><w:tblBorders>'+nil+'</w:tblBorders><w:tblLayout w:type="fixed"/><w:tblCellMar><w:top w:w="0" w:type="dxa"/><w:left w:w="0" w:type="dxa"/><w:bottom w:w="0" w:type="dxa"/><w:right w:w="0" w:type="dxa"/></w:tblCellMar><w:tblCaption w:val="'+cap+'"/></w:tblPr><w:tblGrid>'+''.join(f'<w:gridCol w:w="{w}"/>' for w in widths)+'</w:tblGrid>'+''.join(r)+'</w:tbl>'
 tables.append({'caption':cap,'rows':len(rows),'depths':depths,'assumption_open_rows':opens,'widths':widths,'first':f'D355{rows[0][2]:04X}','last':f'D355{rows[-1][2]:04X}'})
 return out
lines=[(l.split('|',1)[0],l.split('|',1)[1],i) for i,l in enumerate((P/'derrida-second.txt').read_text().splitlines(),1) if l.strip()]
# exact heading context only; classify fitch scopes without using text regex as a substitute for proof
segments={
'البرهان الأول: النقد الداخلي':[(1,5,[1,1,2,2,0],{1:1,3:2,4:2}),(6,10,[1,1,2,2,0],{1:1,3:2,4:2})],
'القسم الأول: ملاك الدلالة وصحة الانتقال':[(1,7,[1,1,1,2,2,1,0],{1:1,4:2,5:2})],
'القسم الثاني: تمام الاستدلال وامتداد التأويل':[(1,7,[1,1,1,2,2,1,0],{1:1,4:2,5:2}),(8,18,[1,1,1,1,1,1,2,2,2,1,0],{1:1,7:2})],
'القسم الثالث: المرجع والصدق':[(1,7,[1,1,1,1,1,1,0],{1:1})],
'القسم الرابع: سلب أصول الإلزام':[(2,11,[0,1,1,1,1,1,1,1,1,0],{2:1,3:1})],
'القسم الأول: النقد الداخلي':[(1,6,[1,1,1,2,2,0],{1:1,4:2,5:2})],
'القسم الثاني: النقد الخارجي':[(1,6,[1,1,1,2,2,0],{1:1,4:2,5:2})]
}
body=[];head='';j=0
while j<len(lines):
 k,t,i=lines[j]
 if k=='H':head=t
 if k=='S':
  num=int(t.split()[0])
  match=next((q for q in segments.get(head,[]) if q[0]==num),None)
  if match:
   first,last,ds,ops=match;n=last-first+1; rows=lines[j:j+n];assert all(r[0]=='S' and int(r[1].split()[0])==first+ix for ix,r in enumerate(rows))
   body.append(table(rows,'DerridaFitch'+str(len(tables)+1),ds,ops));j+=n;continue
 body.append(par(k,t,i));j+=1
body=''.join(body).encode()
ann=[]
for i,l in enumerate((P/'closure-objection-second.txt').read_text().splitlines(),1):
 if l.strip():
  kind,t=l.split('|',1);ann.append(par(kind,t,i,anchor=f'D355F{i:03X}'))
ann=''.join(ann).encode()
fadd=[]
for n,t in notes.items():
 id=f'D355E{int(n[1:]):03X}';assert id.encode() not in allids;allids.add(id.encode())
 fadd.append(f'<w:footnote w:id="{footids[n]}"><w:p w14:paraId="{id}" w14:textId="77777777"><w:pPr><w:pStyle w:val="FootnoteText"/><w:bidi w:val="1"/><w:jc w:val="right"/><w:spacing w:before="0" w:after="0" w:line="240" w:lineRule="auto"/></w:pPr><w:r><w:rPr><w:rStyle w:val="FootnoteReference"/><w:vertAlign w:val="superscript"/><w:rtl w:val="1"/></w:rPr><w:footnoteRef/></w:r><w:r>{runs.format(B=0,SZ=20)}<w:t xml:space="preserve"> {escape(t)}</w:t></w:r></w:p></w:footnote>')
 records.append({'anchor':id,'kind':'F','text':' '+t,'sha256':sha((' '+t).encode()),'note_id':footids[n]})
fadd=''.join(fadd).encode(); assert f.endswith(b'</w:footnotes>')
fx=f[:-len(b'</w:footnotes>')]+fadd+b'</w:footnotes>'
# descending insert positions; unchanged surrounding markup and ZIP payload
xx=x[:b.start()]+body+x[b.start():];xx=xx[:d.start()]+ann+xx[d.start():]
assert xx.replace(body,b'',1).replace(ann,b'',1)==x
assert fx.replace(fadd,b'',1)==f
out=P/'derrida-native-pilot.docx'
with ZipFile(out,'w',compression=ZIP_DEFLATED,compresslevel=6) as outz:
 for zi in z.infolist():outz.writestr(copy.copy(zi),xx if zi.filename=='word/document.xml' else fx if zi.filename=='word/footnotes.xml' else z.read(zi.filename))
with ZipFile(out) as zz:
 for n in z.namelist():
  if n not in {'word/document.xml','word/footnotes.xml'}:assert zz.read(n)==z.read(n),n
 assert zz.read('word/document.xml')==xx and zz.read('word/footnotes.xml')==fx
def visible(p):
 return ''.join(html.unescape(t.decode()) for t in re.findall(rb'<w:t(?:\s[^>]*?(?<!/))?>([^<]*)</w:t>',p,re.S))
for r in records:
 q=fx if r['kind']=='F' else xx
 pat=rb'<w:p\b[^>]*w14:paraId="'+r['anchor'].encode()+rb'"[^>]*>.*?</w:p>'
 a=list(re.finditer(pat,q,re.S));assert len(a)==1,(r['anchor'],len(a))
 assert visible(a[0].group())==r['text'],r['anchor']
report={'base':str(src),'base_sha256':sha(src.read_bytes()),'candidate':str(out),'candidate_sha256':sha(out.read_bytes()),'placements':[{'after':'7AF70053','before':'5CAADBD4','insertion_sha256':sha(body)},{'after':'6E95B3F3','before':'00256040','insertion_sha256':sha(ann)}],'word_parts_inverse_exact':True,'other_parts_identical':True,'records':records,'fitch_tables':tables,'notes':footids}
(P/'native-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));(P/'signal-insertion.xml').write_bytes(body);(P/'closure-insertion.xml').write_bytes(ann);(P/'footnotes-insertion.xml').write_bytes(fadd)
print(len(records),len(tables),report['candidate_sha256'])
