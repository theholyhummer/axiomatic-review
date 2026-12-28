from intro_edits import SIGNAL_EDITS as EDITS
from zipfile import ZipFile
import re,copy,hashlib,json,sys
from pathlib import Path
from lxml import etree as E
from xml.sax.saxutils import escape
W='http://schemas.openxmlformats.org/wordprocessingml/2006/main'; K='http://schemas.microsoft.com/office/word/2010/wordml'; q=lambda k:'{'+W+'}'+k
base,out=map(Path,sys.argv[1:3])
sha=lambda x:hashlib.sha256(x).hexdigest()
with ZipFile(base) as z:
 raw=z.read('word/document.xml')
 manifest=[]; models=[]
 for id,edits in EDITS.items():
  # locate anchored native raw paragraph; w:p opening tag has paraId; closing w:p unique to this nonnested text paragraph.
  key=b':paraId="'+id.encode()+b'"'
  assert raw.count(key)==1,(id,raw.count(key))
  kpos=raw.index(key); start=raw.rfind(b'<',0,kpos); tag=raw[start+1:raw.index(b' ',start)]
  assert tag.endswith(b':p'),(id,tag)
  closing=b'</'+tag+b'>'; end=raw.index(closing,kpos)+len(closing)
  old=raw[start:end]; new=old
  parse=lambda p:E.fromstring(b'<wrapper xmlns:w="'+W.encode()+b'" xmlns:w14="'+K.encode()+b'">'+p+b'</wrapper>')
  # raw replacement inside individual text, never XML markup; existing formatting preserved
  for a,b in edits:
   aa=escape(a).encode();bb=escape(b).encode()
   assert new.count(aa)==1,(id,a,new.count(aa))
   new=new.replace(aa,bb,1)
  # text extraction regex because native tag may carry many namespace declarations (parse with root ns for actual check below).
  def t(x):
   r=re.findall(rb'<(?:w|ns0):t(?:\s[^>]*)?>(.*?)</(?:w|ns0):t>',x,re.S)
   from html import unescape
   return ''.join(unescape(p.decode()) for p in r)
  before=t(old);after=t(new)
  expected=before
  for a,b in edits:expected=expected.replace(a,b,1)
  assert expected==after and before!=after
  manifest.append({'anchor':id,'before_sha256':sha(old),'after_sha256':sha(new),'text_before':before,'text_after':after,'old_xml':old.decode(),'new_xml':new.decode()})
  models.extend([{'anchor':id,'version':'before','text':before},{'anchor':id,'version':'explicit-work-attribution','text':after}])
  raw=raw[:start]+new+raw[end:]
 # inverse and all other parts
 inv=raw
 for p in reversed(manifest):
  a=p['new_xml'].encode();b=p['old_xml'].encode()
  assert inv.count(a)==1;inv=inv.replace(a,b,1)
 assert inv==z.read('word/document.xml')
 # parse XML after change, check all target text, count notes and IDs
 root=E.fromstring(raw)
 for p in manifest:
  matches=root.xpath('//*[@w14:paraId=$id]',namespaces={'w14':K},id=p['anchor']);assert len(matches)==1
  assert ''.join(v.text or '' for v in matches[0].iter(q('t')))==p['text_after']
 with ZipFile(out,'w') as w:
  for i in z.infolist():w.writestr(copy.copy(i),raw if i.filename=='word/document.xml' else z.read(i))
 with ZipFile(out) as w:
  assert all(w.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
Path('spinoza-attribution/signal-native-report.json').write_text(json.dumps({'source_sha256':sha(base.read_bytes()),'candidate_sha256':sha(out.read_bytes()),'changes':manifest,'inverse':True,'all_other_parts_exact':True},ensure_ascii=False,indent=2))
Path('spinoza-attribution/signal-model-input.json').write_text(json.dumps(models,ensure_ascii=False,indent=2))
print(len(manifest),sha(out.read_bytes()))
