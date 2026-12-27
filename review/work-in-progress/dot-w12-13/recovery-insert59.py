from pathlib import Path
from zipfile import ZipFile
from lxml import etree
from xml.sax.saxutils import escape
import json,re,html,hashlib,copy,urllib.request
D=Path('w12-13-recovery');src=D/'prior485-reconciled.docx';col=Path('colleague-w8-20/candidate3209-r24-NOT-FINAL.docx');out=D/'prior485-additions59.docx';sha=lambda b:hashlib.sha256(b).hexdigest();assert sha(col.read_bytes())=='bb17e6355be3fef5d5bb8e509dbf354c57878440f5cb0162a324941a4d82e2b2'
ns={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
f=D/'new-critique-revisions.tsv'
if not f.exists():f.write_bytes(urllib.request.urlopen('https://raw.githubusercontent.com/theholyhummer/axiomatic-review/aa7d95fdf7d5c77c0cac84aca9259aab6fb0bc25/review/work-in-progress/dot-w12-13/recovery-critique-revisions59-REAPPLY.tsv').read())
new=dict(l.rstrip('\n').split('\t',1)for l in open(f));assert len(new)==59
WT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
def slots(b):return [html.unescape((m[2]or b'').decode())for m in re.finditer(WT,b,re.S)]
def para_re(k):return re.compile(rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',re.S)
start=lambda x,k:para_re(k).search(x).start()
def edit_para(b,k,val):
 P=para_re(k);m=P.search(b);assert m,k;old=m.group();sl=slots(old);non=[i for i,s in enumerate(sl)if s];assert non
 sl2=sl.copy();sl2[non[0]]=val
 for i in non[1:]:sl2[i]=''
 it=iter(sl2)
 def sub(m):
  v=next(it)
  if m[4]:assert not v;return m.group()
  if v==html.unescape(m[2].decode()):return m.group()
  st=m[1]
  if v and (v[0].isspace()or v[-1].isspace())and b'xml:space='not in st:st=st[:-1]+b' xml:space="preserve">'
  return st+escape(v).encode()+m[3]
 replaced=re.sub(WT,sub,old,flags=re.S);assert ''.join(slots(replaced))==val
 return b[:m.start()]+replaced+b[m.end():],old,replaced
with ZipFile(src)as a,ZipFile(col)as c:
 x=a.read('word/document.xml');cx=c.read('word/document.xml');f=a.read('word/footnotes.xml');cf=c.read('word/footnotes.xml')
 blocks=[('3D956C1D','7CDEB9FC','1A5270C1'),('63E13001','79AB0D00','79AB0D00')]
 inserted=[];rows=[];y=x
 for k,end,dest in blocks:
  block=cx[start(cx,k):start(cx,end)];before=block
  for i,v in new.items():
   if para_re(i).search(block):
    assert not para_re(i).search(x),i
    block,old,nn=edit_para(block,i,v)
    rows.append({'id':i,'first_colleague':''.join(slots(old)),'new':v,'old_xml_sha256':sha(old),'new_xml_sha256':sha(nn),'old_text_sha256':sha(''.join(slots(old)).encode()),'new_text_sha256':sha(v.encode()),'source_group':'Markosian'if k=='3D956C1D'else 'Aristotle'})
  if k=='63E13001':block=block.replace(b'w:footnoteReference w:id="60904"',b'w:footnoteReference w:id="62013"')
  off=start(y,dest);y=y[:off]+block+y[off:]
  inserted.append({'before_anchor':dest,'first_anchor':k,'block_sha256':sha(block),'source_block_sha256':sha(before),'xml':block.decode()})
 assert len(rows)==59
 fp=re.compile(rb'<w:footnote\b[^>]*w:id="60904"[^>]*>.*?</w:footnote>',re.S);fn=fp.search(cf).group();assert b'w:id="62013"' not in f
 fn=fn.replace(b'w:id="60904"',b'w:id="62013"',1)
 for k in re.findall(rb'w14:paraId="([0-9A-F]+)"',fn):
  if k in f:fn=fn.replace(b'w14:paraId="'+k+b'"',b'w14:paraId="62F013AB"')
 fy=f.replace(b'</w:footnotes>',fn+b'</w:footnotes>');assert fy.replace(fn,b'',1)==f
 inv=y
 for q in inserted:inv=inv.replace(q['xml'].encode(),b'',1)
 assert inv==x
 with ZipFile(out,'w')as w:
  w.comment=a.comment
  for item in a.infolist():w.writestr(copy.copy(item),y if item.filename=='word/document.xml'else fy if item.filename=='word/footnotes.xml'else a.read(item.filename))
 with ZipFile(out)as w:
  assert all(a.read(i)==w.read(i)for i in a.namelist()if i not in ['word/document.xml','word/footnotes.xml'])and w.testzip() is None
  assert len(etree.fromstring(w.read('word/document.xml')).xpath('.//w:footnoteReference[@w:id="62013"]',namespaces=ns))==1
  ids=etree.fromstring(w.read('word/document.xml')).xpath('.//w:p/@w14:paraId',namespaces=ns);assert len(ids)==len(set(ids))
report={'base_sha256':sha(src.read_bytes()),'candidate_sha256':sha(out.read_bytes()),'document_before':sha(x),'document_after':sha(y),'footnotes_before':sha(f),'footnotes_after':sha(fy),'new_paragraphs':len(rows),'new_footnote':62013,'inverse_exact':True,'other_parts_exact':True,'blocks':inserted,'footnote_xml':fn.decode(),'rows':rows}
(D/'native-critique-insertion-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));(D/'critique-before-after-model-input.json').write_text(json.dumps([{'anchor':q['id'],'version':v,'text':q[v]}for q in rows for v in ['first_colleague','new']],ensure_ascii=False,indent=2));print(sha(out.read_bytes()),len(rows))
# Previously achieved cf1a454fb2394d7a6bb9dcf05ae354c51cfae4e6974deec58bcbb4ad3ace1f18.
# A single Arabic text adjustment in preserved TSV may yield a new hash; record actual and verify inverse.
