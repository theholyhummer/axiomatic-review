from pathlib import Path
import json,zipfile,copy,re,html,hashlib,base64
from xml.parsers import expat
from lxml import etree as E
R=Path(__file__).resolve().parents[2];D=Path(__file__).resolve().parent;P=json.loads((D/'D2-Q10-SECOND-V2.json').read_text());source=R/'bundle/01-CURRENT-WORKING-WORD.docx';out=D/'Q10-SECOND-V2-NATIVE-PREVIEW.docx';H=lambda b:hashlib.sha256(b if isinstance(b,bytes) else b.encode()).hexdigest();assert H(source.read_bytes())==P['word_sha256'];ns={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'};attr='{'+ns['w14']+'}paraId';T=re.compile(rb'(<w:t(?:\s[^>]*)?>)(.*?)(</w:t>)',re.S)
def bounds(raw):
 p=expat.ParserCreate();s=[];o={}
 def start(tag,attrs):
  if tag=='w:p':s.append((attrs.get('w14:paraId'),p.CurrentByteIndex))
 def end(tag):
  if tag=='w:p':
   a,i=s.pop();j=p.CurrentByteIndex
   if a:assert a not in o;o[a]=(i,raw.index(b'>',j)+1 if raw[j:j+2]==b'</' else j)
 p.StartElementHandler=start;p.EndElementHandler=end;p.Parse(raw,True);return o
parts={'7A10E013':' بحسب قانونها.','7A10E00F':' بوجوده.'};B=lambda b:base64.b64encode(b).decode();ops=[]
with zipfile.ZipFile(source) as z:
 raw=z.read('word/document.xml');bd=bounds(raw);root=E.fromstring(raw);ps=root.xpath('//w:p',namespaces=ns);ix={p.get(attr):i for i,p in enumerate(ps) if p.get(attr)};ed=[]
 for row in P['rows']:
  a=row['anchor'];i,j=bd[a];old=raw[i:j];el=ps[ix[a]];curr=''.join(el.xpath('.//w:t/text()',namespaces=ns));assert curr==row['before']['text'] and H(E.tostring(el))==row['before']['xml_serialized_sha256'];oldparts=[html.unescape(m.group(2).decode()) for m in T.finditer(old)];assert ''.join(oldparts)==curr
  new=row['after'];segs=[new]
  if a in parts:
   cut=new.index(parts[a])+len(parts[a]);segs=[new[:cut],new[cut:]];assert segs[1].startswith(' ')
  assert len(segs)==len(oldparts);it=iter(segs);after=T.sub(lambda m:m.group(1)+html.escape(next(it),quote=False).encode()+m.group(3),old);assert T.sub(lambda m:m.group(1)+m.group(3),old)==T.sub(lambda m:m.group(1)+m.group(3),after)
  assert ''.join(html.unescape(m.group(2).decode()) for m in T.finditer(after))==new;ed.append((i,j,after));ops.append(dict(operation_id=row['operation']+'-PREVIEW',paraId=a,before=curr,after=new,before_sha256=H(curr),after_sha256=H(new),raw_before_sha256=H(old),raw_after_sha256=H(after),raw_before_b64=B(old),raw_after_b64=B(after),note_ids=row['footnote_ids'],native_runs=len(segs),note_anchor_preserved=True))
 xml=raw
 for i,j,v in sorted(ed,reverse=True):xml=xml[:i]+v+xml[j:]
 rb=bounds(xml);r2=E.fromstring(xml);p2=r2.xpath('//w:p',namespaces=ns);assert len(ps)==len(p2)
 changes=[]
 for a,b in zip(ps,p2):
  assert a.get(attr)==b.get(attr)
  if E.tostring(a)!=E.tostring(b):changes.append(a.get(attr));assert a.get(attr) in [o['paraId'] for o in ops]
 assert set(changes)=={o['paraId'] for o in ops}; inverse=xml
 for op in reversed(ops):
  x=base64.b64decode(op['raw_after_b64']); y=base64.b64decode(op['raw_before_b64']);assert inverse.count(x)==1;inverse=inverse.replace(x,y,1)
 assert inverse==raw
 with zipfile.ZipFile(out,'w') as w:
  w.comment=z.comment
  for i in z.infolist():w.writestr(copy.copy(i),xml if i.filename=='word/document.xml' else z.read(i.filename))
 with zipfile.ZipFile(out) as w:
  assert not w.testzip();assert [x for x in z.namelist() if z.read(x)!=w.read(x)]==['word/document.xml']
 actual=[]
 for o in ops:
  p=p2[ix[o['paraId']]];t=''.join(p.xpath('.//w:t/text()',namespaces=ns));assert t==o['after'];actual.append(dict(anchor=o['paraId'],version='actual_native_preview',text=t))
 (D/'ACTUAL-PREVIEW-MODEL-INPUT.json').write_text(json.dumps(actual,ensure_ascii=False,indent=2));(D/'NATIVE-PREVIEW-RECEIPT.json').write_text(json.dumps(dict(status='native preview only; NOT adopted',before_sha256=H(source.read_bytes()),after_sha256=H(out.read_bytes()),doc_xml_before=H(raw),doc_xml_after=H(xml),other_parts_exact=len(z.namelist())-1,all_original_paragraphs=len(ps),changed_anchors=changes,exact_inverse=True,footnotes_byte_identical=True,operations=ops),ensure_ascii=False,indent=2));print('verified preview',H(out.read_bytes()),len(ps),changes)
