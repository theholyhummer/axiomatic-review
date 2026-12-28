from drafts import D
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from xml.sax.saxutils import escape
from html import unescape
import sys,re,json,hashlib,copy
base,out=map(Path,sys.argv[1:3]);H=lambda x:hashlib.sha256(x).hexdigest()
with ZipFile(base) as z:
 raw=z.read('word/document.xml');ops=[]; rows=[]
 for id,(a,b) in D.items():
  key=b':paraId="'+id.encode()+b'"';k=raw.index(key);assert raw.count(key)==1
  s=raw.rfind(b'<',0,k);tag=raw[s+1:raw.index(b' ',s)];cl=b'</'+tag+b'>';end=raw.index(cl,k)+len(cl);old=raw[s:end]
  ts=list(re.finditer(rb'<(?:w|ns0):t(?:\s[^>]*)?>(.*?)</(?:w|ns0):t>',old,re.S));assert ts
  before=''.join(unescape(x.group(1).decode()) for x in ts)
  # All six paragraphs are single content runs or a styled prefix followed by a main run.
  if len(ts)==1:
   t=ts[0];new=old[:t.start(1)]+escape(a).encode()+old[t.end(1):]
  else:
   assert not re.search(rb'footnoteReference|endnoteReference|bookmark(Start|End)|fldChar|instrText',old),(id,'semantic marker in multirun')
   pivot=a.rfind('('); assert pivot>0
   chunks=[a[:pivot]]+['']*(len(ts)-2)+[a[pivot:]]
   new=old
   for t,v in reversed(list(zip(ts,chunks))):new=new[:t.start(1)]+escape(v).encode()+new[t.end(1):]
  assert before.strip()!=a
  ops.append((s,end,old,new,id,before,a,b))
  rows.extend([{'anchor':id,'version':'before','text':before},{'anchor':id,'version':'selected','text':a},{'anchor':id,'version':'independent','text':b}])
 ops.sort();pos=0;parts=[]
 for s,e,old,new,*_ in ops:parts.extend((raw[pos:s],new));pos=e
 parts.append(raw[pos:]);newxml=b''.join(parts);E.fromstring(newxml)
 inverse=newxml
 for _,_,old,new,*_ in reversed(ops):assert inverse.count(new)==1;inverse=inverse.replace(new,old,1)
 assert inverse==raw
 with ZipFile(out,'w') as w:
  for i in z.infolist():w.writestr(copy.copy(i),newxml if i.filename=='word/document.xml' else z.read(i))
 with ZipFile(out) as w:assert all(w.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
report={'source_sha':H(base.read_bytes()),'candidate_sha':H(out.read_bytes()),'inverse_exact':True,'other_parts_exact':True,'changes':[{'id':id,'old_xml':old.decode(),'new_xml':new.decode(),'before':before,'after':a,'other_draft':b} for _,_,old,new,id,before,a,b in ops]}
Path('w00-07-root/w0-foundation/native-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));Path('w00-07-root/w0-foundation/model-input.json').write_text(json.dumps(rows,ensure_ascii=False,indent=2));print(report['candidate_sha'],len(report['changes']))
