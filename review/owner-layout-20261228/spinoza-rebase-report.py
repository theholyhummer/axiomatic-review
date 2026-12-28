import sys,json,copy,hashlib
from zipfile import ZipFile
from pathlib import Path
from lxml import etree as E
base,out,rep=map(Path,sys.argv[1:4]); R=json.loads(rep.read_text()); H=lambda x:hashlib.sha256(x).hexdigest()
with ZipFile(base) as z:
 old=z.read('word/document.xml'); changes=[]
 for op in R['changes']:
  a=op['old_xml'].encode();b=op['new_xml'].encode();key=b':paraId="'+op['anchor'].encode()+b'"'
  k=old.find(key);assert k>=0 and old.find(key,k+len(key))<0,op['anchor']
  s=old.rfind(b'<',0,k);assert old[s:s+len(a)]==a,('lock drift',op['anchor'])
  changes.append((s,s+len(a),a,b))
 changes.sort(); cursor=0; parts=[];prev=0
 for s,e,a,b in changes:
  assert s>=cursor;parts.append(old[cursor:s]);parts.append(b);cursor=e
 parts.append(old[cursor:]);new=b''.join(parts)
 # inverse from recorded offsets and untouched intervals
 inv=[];cur=0;newpos=0
 for s,e,a,b in changes:
  gap=s-cur;inv.append(new[newpos:newpos+gap]);newpos+=gap;assert new[newpos:newpos+len(b)]==b;inv.append(a);newpos+=len(b);cur=e
 inv.append(new[newpos:]);assert b''.join(inv)==old
 E.fromstring(new)
 with ZipFile(out,'w') as w:
  for i in z.infolist():w.writestr(copy.copy(i),new if i.filename=='word/document.xml' else z.read(i))
 with ZipFile(out) as w:
  assert all(w.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
 print(json.dumps({'count':len(changes),'source_sha256':H(base.read_bytes()),'target_sha256':H(out.read_bytes()),'inverse':True,'outside_parts_exact':True}))
