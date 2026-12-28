import json,re,zipfile,hashlib,html,copy,sys
from pathlib import Path
from lxml import etree as E
d=Path(__file__).parent
base=Path(sys.argv[1])
z=zipfile.ZipFile(base);doc=z.read('word/document.xml');foot=z.read('word/footnotes.xml')
sha=lambda b:hashlib.sha256(b).hexdigest()
locks={"51094424":"0ced4e6bc3a2aa0826dbcdc14823d8f225a88dd034edf818c6ff8c1a619833c2","7D4B0000":"4486498316ffb9ebb43232303ac75d180d4812d2330727fa1619cf020be18b7c","5990DD9B":"d38a19ff36fae23021592191586e84654dd1886e0b390c18b038cd4c58f53ad2","2005D1B4":"793e5f5a4d0a962bca1eb7dd60f1da87bd27044b4261e0ed520619dc3a168562","68C82803":"086c54a1474ff9b83258a9c1d8bb34cabad9707bb246df30eb9e2fa31c1554bf","155F2E64":"ced7a1e6f43a361970565077949037d24a6cc7bcc9fde6aae4718314f4793bea","7A25700A":"0bbe2f75ba5d2d4429b1fb33eb7b078ef607183a3c78cb69f1e18c19b2ad6b1c","0C3661D0":"6805a37b2b74e60084a06bab8bbd07eaca80b2e2fef3e5ed362e778a38a8f2eb","430B66DF":"eb6fd58060d35b4ebd40f6c50a8c7e4817f1d2d79e2a577569da2ae54ef45ead","48C73EC8":"24c02acd50235c84454636719d5f1d48f704f08511b3cc06ada100435d22620d","1EC05427":"bf23b3cf1ed867c32a63108c5142ff91fcfb2a00de8e2222aaa20e515e7257eb","01FCCDEF":"8bab1d2990474348fdb399a6135e865b864138b71e979e092165a7303ac18ab6","1002C2C0":"c2073f5163b380851e8990e1daee6fa736b9c1640540ce1f397e4251b4b9782d"}
def get(a):
 m=list(re.finditer(rb'<w:p\b[^>]*w14:paraId="'+a.encode()+rb'"[^>]*>.*?</w:p>',doc,re.S));assert len(m)==1,a;return m[0]
for a,v in locks.items():assert sha(get(a).group())==v,(a,sha(get(a).group()),v)
a=get('51094424');b=get('7D4B0000');assert a.end()<=b.start()
# Every baseline paragraph must be present unchanged and in order; compare text, not styling.
base_rows=json.loads((d/'native-rows.json').read_text())
assert len(base_rows)==135
ns={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main'}
root=E.fromstring(doc);pindex={p.get('{http://schemas.microsoft.com/office/word/2010/wordml}paraId'):p for p in root.xpath('.//w:p',namespaces=ns)}
last=a.end()
for i,row in enumerate(base_rows):
 pid=sha(f'NCG-01:{i}'.encode())[:8].upper();m=get(pid);assert last<=m.start()<b.start(),pid;last=m.end()
 assert ''.join(pindex[pid].xpath('.//w:t/text()',namespaces=ns))==row[1],pid
assert not doc[last:b.start()].strip(), 'baseline must directly precede Aquinas'
# Root's separate verified proof block may occupy this gap. Insert immediately before the Aquinas title.
used=set(re.findall(rb'w14:paraId="([A-Fa-f0-9]{8})"',doc+foot));pids=[]
def alloc(key):
 x=sha(key.encode())[:8].upper();assert x.encode() not in used,x;used.add(x.encode());pids.append(x);return x
def part(raw,tag):
 m=re.search(fr'<w:{tag}\b[^>]*>.*?</w:{tag}>'.encode(),raw,re.S);assert m,tag;return m.group().decode()
H=get('7A0200B0').group();P=get('7A0200B1').group();S=get('14EAAFF2').group()
hp,hr=part(H,'pPr'),part(H,'rPr');pp,pr=part(P,'pPr'),part(P,'rPr')
step_p=part(S,'pPr');step_r=re.search(rb'<w:r(?:\s[^>]*)?>.*?</w:r>',S,re.S).group();sr=part(step_r,'rPr')
ft=re.search(rb'<w:footnote w:id="1">.*?</w:footnote>',foot,re.S).group();fp=part(ft,'pPr')
reference=re.search(rb'<w:r><w:rPr>.*?</w:rPr><w:footnoteRef/></w:r>',ft,re.S).group().decode()
fr=part(re.findall(rb'<w:r>.*?</w:r>',ft,re.S)[1],'rPr')
rows=json.loads((d/'supplement-native-rows.json').read_text());nid=max(int(x) for x in re.findall(rb'<w:footnote w:id="(-?\d+)"',foot))+1
def para(pid,txt,ppr,rpr,extra=''):
 return f'<w:p w14:paraId="{pid}" w14:textId="77777777">{ppr}<w:r>{rpr}<w:t xml:space="preserve">{html.escape(txt)}</w:t></w:r>{extra}</w:p>'
notes=[];out=[];records=[]
for i,row in enumerate(rows):
 typ,txt=row[:2];pid=alloc(f'NCG-02:{i}');extra=''
 if len(row)>2:
  n=alloc(f'NCG-02:note:{i}')
  notes.append(f'<w:footnote w:id="{nid}"><w:p w14:paraId="{n}" w14:textId="77777777">{fp}{reference}<w:r>{fr}<w:t xml:space="preserve"> {html.escape(row[2])}</w:t></w:r></w:p></w:footnote>')
  extra=reference.replace('<w:footnoteRef/>',f'<w:footnoteReference w:id="{nid}"/>');nid+=1
 if typ=='H':ppr,rpr=hp,hr
 elif typ=='SH':ppr,rpr=hp.replace('w:val="Heading3"','w:val="Normal"').replace('</w:pPr>','<w:outlineLvl w:val="9"/></w:pPr>'),hr.replace('w:val="30"','w:val="28"')
 elif typ=='S':ppr,rpr=step_p,sr
 else:ppr,rpr=pp,pr
 if typ in ('H','SH'):
  rpr=re.sub(r'<w:rFonts\b[^>]*/>', '<w:rFonts w:ascii="Reem Kufi" w:hAnsi="Reem Kufi" w:cs="Reem Kufi" w:eastAsia="Reem Kufi"/>',rpr,count=1)
 out.append(para(pid,txt,ppr,rpr,extra));records.append({'i':i,'id':pid,'type':typ,'text':txt})
# Numbered proof paragraphs for countermodel and calculation sequences rather than fictitious Fitch discharge.
# Root may add true Fitch subproofs only after independent proof-structure audit.
ins=''.join(out).encode();fins=''.join(notes).encode();pos=b.start();fpos=foot.rindex(b'</w:footnotes>')
doc2=doc[:pos]+ins+doc[pos:];foot2=foot[:fpos]+fins+foot[fpos:]
assert doc2[:pos]+doc2[pos+len(ins):]==doc
assert foot2[:fpos]+foot2[fpos+len(fins):]==foot
for x in (doc2,foot2):E.fromstring(x)
dest=d/'noncosmological-god-proof-supplement-pilot.docx'
with zipfile.ZipFile(dest,'w') as w:
 for info in z.infolist():w.writestr(copy.copy(info),doc2 if info.filename=='word/document.xml' else foot2 if info.filename=='word/footnotes.xml' else z.read(info.filename))
with zipfile.ZipFile(dest) as w:
 assert w.testzip() is None
 assert all(w.read(k)==z.read(k) for k in z.namelist() if k not in ('word/document.xml','word/footnotes.xml'))
(d/'supplement-insert-document.xml').write_bytes(ins);(d/'supplement-insert-footnotes.xml').write_bytes(fins)
plan=dict(base_sha=sha(base.read_bytes()),candidate_sha=sha(dest.read_bytes()),document_pos=pos,footnote_pos=fpos,document_before=sha(doc),document_after=sha(doc2),footnote_before=sha(foot),footnote_after=sha(foot2),insertion_sha=sha(ins),note_insertion_sha=sha(fins),source_anchor={'after':'51094424','before':'7D4B0000'},rows=len(rows),steps=sum(r[0]=='S' for r in rows),notes=len(notes),paraIds=pids,records=records,inverse_exact=True)
(d/'supplement-native-manifest.json').write_text(json.dumps(plan,ensure_ascii=False,indent=2));print(plan['candidate_sha'],len(rows),len(notes),len(pids))
