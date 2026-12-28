from zipfile import ZipFile
from pathlib import Path
from lxml import etree as E
from html import unescape
from xml.sax.saxutils import escape
import sys,re,json,hashlib,copy
from texts import PRE,ROWS,SMALL
base,out=map(Path,sys.argv[1:3]); H=lambda x:hashlib.sha256(x).hexdigest()
W='http://schemas.openxmlformats.org/wordprocessingml/2006/main';K='http://schemas.microsoft.com/office/word/2010/wordml';q=lambda k:'{'+W+'}'+k
nid='9401';npid='7EDCA201'
note_text='G. W. F. Hegel, Wissenschaft der Logik, Buch I, Seinslogik (1832), Qualität, Kap. 1: Sein, A. Sein, B. Nichts, C. Werden; Miller edition paragraph numbering §§ 131–134. See also §185 on Aufheben. النص الألماني: hegel-system.de/de/werke/05/05-01.htm.'
with ZipFile(base) as z:
 raw=z.read('word/document.xml');oldnotes=z.read('word/footnotes.xml')
 def locate(id):
  key=b':paraId="'+id.encode()+b'"';assert raw.count(key)==1,id
  k=raw.index(key);s=raw.rfind(b'<',0,k);tag=raw[s+1:raw.index(b' ',s)];cl=b'</'+tag+b'>';e=raw.index(cl,k)+len(cl)
  return s,e,raw[s:e]
 def text(p):
  return ''.join(unescape(x.decode()) for x in re.findall(rb'<(?:w|ns0):t(?:\s[^>]*)?>(.*?)</(?:w|ns0):t>',p,re.S))
 def settext(p,t):
  ms=list(re.finditer(rb'<(?:w|ns0):t(?:\s[^>]*)?>(.*?)</(?:w|ns0):t>',p,re.S));assert len(ms)==1,(text(p),len(ms));m=ms[0]
  return p[:m.start(1)]+escape(t).encode()+p[m.end(1):]
 newids=[p[0] for p in PRE+ROWS[1:]]+[npid];assert len(set(newids))==len(newids)
 for id in newids:assert b':paraId="'+id.encode()+b'"' not in raw and b':paraId="'+id.encode()+b'"' not in oldnotes
 s,e,template=locate('5675699B');assert b'footnoteReference' not in template and b'bookmark' not in template
 def newp(id,t):
  p=settext(template,t)
  return p.replace(b':paraId="5675699B"',b':paraId="'+id.encode()+b'"',1)
 # Exact native note reference run from original Hegel prelude, new note ID only.
 _,_,pre=locate('697E6C15')
 rr=next(m.group(0) for m in re.finditer(rb'<w:r(?:\s[^>]*)?>.*?</w:r>',pre,re.S) if b'footnoteReference w:id="169"' in m.group(0))
 rr=rr.replace(b'w:id="169"',b'w:id="'+nid.encode()+b'"')
 preparas=[]
 for i,(id,a,b) in enumerate(PRE):
  p=newp(id,a)
  if i==0:p=p.replace(b'</w:p>',rr+b'</w:p>',1)
  preparas.append(p)
 # preserve existing first original anchor and add new IDs on every following proof line.
 proof=b''.join(newp(id,a) for id,a,b in ROWS)
 ops=[(s,e,template,proof,'central-proof-split')]
 pos,_,origpre=locate('697E6C15')
 ops.append((pos,pos,b'',b''.join(preparas),'prelude'))
 for id,(a,b) in SMALL.items():
  x,y,old=locate(id);ops.append((x,y,old,settext(old,a),id))
 ops.sort();cur=0;parts=[]
 for x,y,old,new,id in ops:assert x>=cur;parts.extend([raw[cur:x],new]);cur=y
 parts.append(raw[cur:]);target=b''.join(parts);E.fromstring(target)
 inverse=target
 for _,_,old,new,_ in reversed(ops):assert inverse.count(new)==1;inverse=inverse.replace(new,old,1)
 assert inverse==raw
 # Clone exact source note format. Existing original 169 unchanged.
 nr=E.fromstring(oldnotes);assert not any(x.get(q('id'))==nid for x in nr.iter(q('footnote')))
 nt=next(x for x in nr.iter(q('footnote')) if x.get(q('id'))=='8960');nt=copy.deepcopy(nt);nt.set(q('id'),nid)
 ps=list(nt.iter(q('p')));assert len(ps)==1;ps[0].set('{'+K+'}paraId',npid)
 tt=list(nt.iter(q('t')));assert len(tt)==1;tt[0].text=' '+note_text
 note_xml=E.tostring(nt,encoding='UTF-8',with_tail=False)
 assert oldnotes.count(b'</w:footnotes>')==1
 nnew=oldnotes.replace(b'</w:footnotes>',note_xml+b'</w:footnotes>',1);assert nnew.replace(note_xml,b'',1)==oldnotes;E.fromstring(nnew)
 with ZipFile(out,'w') as w:
  for i in z.infolist():w.writestr(copy.copy(i),target if i.filename=='word/document.xml' else nnew if i.filename=='word/footnotes.xml' else z.read(i))
 with ZipFile(out) as w:assert all(w.read(n)==z.read(n) for n in z.namelist() if n not in ('word/document.xml','word/footnotes.xml'))
 model=[]
 for id,a,b in PRE+ROWS:model.extend([{'anchor':id,'version':'selected','text':a},{'anchor':id,'version':'independent','text':b}])
 for id,(a,b) in SMALL.items():model.extend([{'anchor':id,'version':'selected','text':a},{'anchor':id,'version':'independent','text':b}])
 report={'input_sha':H(base.read_bytes()),'candidate_sha':H(out.read_bytes()),'op_count':len(ops),'new_ids':newids,'note':{'id':nid,'text':note_text},'source_refs':['Wissenschaft der Logik §§131–134, 185; primary German text: https://hegel-system.de/de/werke/05/05-01.htm','Miller paragraphs confirmed https://www.marxists.org/reference/archive/hegel/works/hl/hlbeing.htm'],'ops':[{'id':id,'old':old.decode(),'new':new.decode()}for _,_,old,new,id in ops],'inverse_exact':True,'all_outside_parts_exact':True,'visual_and_model_pending':True}
 Path('w00-07-root/hegel/native-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));Path('w00-07-root/hegel/model-input.json').write_text(json.dumps(model,ensure_ascii=False,indent=2))
 print(report['candidate_sha'],len(newids),'fresh para IDs')
