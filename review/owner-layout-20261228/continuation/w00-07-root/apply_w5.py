from zipfile import ZipFile
from pathlib import Path
from lxml import etree as E
from xml.sax.saxutils import escape
from html import unescape
from w5_drafts import drafts,final
import sys,copy,re,hashlib,json
W='http://schemas.openxmlformats.org/wordprocessingml/2006/main';K='http://schemas.microsoft.com/office/word/2010/wordml';q=lambda k:'{'+W+'}'+k
base,out=map(Path,sys.argv[1:3]); H=lambda x:hashlib.sha256(x).hexdigest()
with ZipFile(base) as z:
 raw=z.read('word/document.xml'); ops=[];models=[]
 for id,after in final.items():
  key=b':paraId="'+id.encode()+b'"';k=raw.index(key);assert raw.count(key)==1
  s=raw.rfind(b'<',0,k);tag=raw[s+1:raw.index(b' ',s)];cl=b'</'+tag+b'>';e=raw.index(cl,k)+len(cl)
  old=raw[s:e];ts=list(re.finditer(rb'<(?:w|ns0):t(?:\s[^>]*)?>(.*?)</(?:w|ns0):t>',old,re.S))
  before=''.join(unescape(x.group(1).decode()) for x in ts)
  if id=='55249B13':
   assert len(ts)==3;after=''.join(unescape(x.group(1).decode()) for x in ts[:2])+after
   target=ts[-1];new=old[:target.start(1)]+escape(final[id]).encode()+old[target.end(1):]
   draft2=''.join(unescape(x.group(1).decode()) for x in ts[:2])+drafts[id][1]
  else:
   assert len(ts)==1,(id,len(ts));target=ts[0];new=old[:target.start(1)]+escape(after).encode()+old[target.end(1):]; draft2=drafts[id][1]
  assert old!=new and before!=after
  ops.append((s,e,old,new,id,before,after,draft2));models.extend([{'anchor':id,'version':'original-current','text':before},{'anchor':id,'version':'draft-selected','text':after},{'anchor':id,'version':'independent-second','text':draft2}])
 ops.sort();cursor=0;parts=[]
 for s,e,old,new,*_ in ops:parts.extend([raw[cursor:s],new]);cursor=e
 parts.append(raw[cursor:]);newxml=b''.join(parts)
 assert E.fromstring(newxml) is not None
 inv=newxml
 for _,_,old,new,*_ in reversed(ops):assert inv.count(new)==1;inv=inv.replace(new,old,1)
 assert inv==raw
 with ZipFile(out,'w') as w:
  for i in z.infolist():w.writestr(copy.copy(i),newxml if i.filename=='word/document.xml' else z.read(i))
 with ZipFile(out) as w:assert all(w.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
report={'input_sha256':H(base.read_bytes()),'candidate_sha256':H(out.read_bytes()),'inverse_exact':True,'all_other_parts_exact':True,'changes':[{'id':id,'old_xml':old.decode(),'new_xml':new.decode(),'old_text':before,'new_text':after,'second_draft':alt} for _,_,old,new,id,before,after,alt in ops],'status':'source-role/proof reconstruction draft; further Lean, model, visual and source checks required'}
Path('w00-07-root/w5-native-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));Path('w00-07-root/w5-model-input.json').write_text(json.dumps(models,ensure_ascii=False,indent=2));print(report['candidate_sha256'],len(ops))
