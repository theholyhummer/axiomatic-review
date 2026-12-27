from pathlib import Path
import json,zipfile,re,html,hashlib,copy,sys
from xml.sax.saxutils import escape
D=Path(__file__).parent
base,out,rowsfile,lockfile,reportfile=map(Path,sys.argv[1:6])
rows=json.load(open(rowsfile));locks=json.load(open(lockfile));sha=lambda b:hashlib.sha256(b).hexdigest()
# These are the exact old nested assumption rails to collapse, plus the
# original result row that must be outside the sole reductio.
nested={'1DB60088','6A3F1508','1116B385','2EF1A01A','0697D46C'}
discharge='09BCF7F2'
assumption={'7F0A9CE1','55315F72','62276E0E'}|nested
with zipfile.ZipFile(base) as z:
 raw=z.read('word/document.xml');before=raw;edits=[];retained=[]
 for r in rows:
  a=r['anchor']; q=list(re.finditer(rb'<w:p\b[^>]*w14:paraId="'+a.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S));assert len(q)==1,a
  m=q[0];old=m.group();t=list(re.finditer(rb'(<w:t(?:\s[^>]*)?>)(.*?)(</w:t>)',old,re.S));assert len(t)>=1,a
  prior=''.join(html.unescape(x[2].decode()) for x in t);assert prior==locks[a]['text'],a
  if 'first' not in r:
   retained.append(dict(anchor=a,text=prior,sha256=sha(prior.encode())));continue
  s=r['selected_side'];target=r[s];assert sha(target.encode())==r[s+'_sha256']
  assert b'footnoteReference' not in old and b':oMath' not in old and b'<w:hyperlink' not in old
  if len(t)==1:values=[target]
  else:
   # New slot mapping must be explicitly independently supplied after
   # reading each actual run and its role.
   values=r['selected_slots'];assert len(values)==len(t) and ''.join(values)==target,a
  new=old
  for x,v in reversed(list(zip(t,values))):
   new=new[:x.start(2)]+escape(v).encode()+new[x.end(2):]
  if a in nested or a==discharge:
   begin=raw.rfind(b'<w:tr>',0,m.start());end=raw.find(b'</w:tr>',m.end())+len(b'</w:tr>')
   assert begin>=0 and end>m.end() and raw.find(b'</w:tr>',begin,m.start())<0,a
   oldrow=raw[begin:end];assert oldrow.count(old)==1
   cs=list(re.finditer(rb'<w:tc>.*?</w:tc>',oldrow,re.S))
   if a in nested:
    assert len(cs)==3,a
    parent,sub,body=cs
    assert b'<w:tcW w:w="240" w:type="dxa"/>' in sub.group() and b'<w:right w:val="single"' in sub.group() and b'w14:paraId' not in sub.group()
    assert b'<w:tcW w:w="9986" w:type="dxa"/>' in body.group() and b'<w:gridSpan' not in body.group()
    nb=body.group().replace(old,new,1).replace(b'<w:tcW w:w="9986" w:type="dxa"/>',b'<w:tcW w:w="10226" w:type="dxa"/><w:gridSpan w:val="2"/>',1)
    if a=='1DB60088':
     # The start of the obsolete nested assumption was bottom-marked;
     # remove its horizontal assumption line from the remaining body.
     nb=re.sub(rb'<w:bottom w:val="single"[^>]*/>',b'<w:bottom w:val="nil"/>',nb,count=1)
    newrow=oldrow[:sub.start()]+oldrow[sub.end():body.start()]+nb+oldrow[body.end():]
   else:
    assert len(cs)==2,a
    rail,body=cs;assert b'<w:tcW w:w="240" w:type="dxa"/>' in rail.group() and b'<w:right w:val="single"' in rail.group() and b'w14:paraId' not in rail.group()
    assert b'<w:tcW w:w="10226" w:type="dxa"/>' in body.group() and b'<w:gridSpan w:val="2"/>' in body.group()
    nb=body.group().replace(old,new,1).replace(b'<w:tcW w:w="10226" w:type="dxa"/>',b'<w:tcW w:w="10466" w:type="dxa"/>',1).replace(b'<w:gridSpan w:val="2"/>',b'<w:gridSpan w:val="3"/>',1)
    newrow=oldrow[:rail.start()]+oldrow[rail.end():body.start()]+nb+oldrow[body.end():]
   edits.append(dict(anchor=a,kind='row',old=oldrow.decode(),new=newrow.decode(),old_sha256=sha(oldrow),new_sha256=sha(newrow),geometry='remove obsolete nested rail' if a in nested else 'discharge outside parent rail'))
   raw=raw[:begin]+newrow+raw[end:]
  elif new!=old:
   edits.append(dict(anchor=a,kind='paragraph',old=old.decode(),new=new.decode(),old_sha256=sha(old),new_sha256=sha(new)))
   raw=raw[:m.start()]+new+raw[m.end():]
 inv=raw
 for e in reversed(edits):
  x=e['old'].encode();y=e['new'].encode();assert inv.count(y)==1,e['anchor'];inv=inv.replace(y,x,1)
 assert inv==before
 geom=[]
 for r in rows:
  a=r['anchor']
  if a not in assumption|{discharge}:continue
  m=re.search(rb'<w:p\b[^>]*w14:paraId="'+a.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S);begin=raw.rfind(b'<w:tr>',0,m.start());end=raw.find(b'</w:tr>',m.end())+len(b'</w:tr>')
  assert begin>=0 and raw.find(b'</w:tr>',begin,m.start())<0
  cs=list(re.finditer(rb'<w:tc>.*?</w:tc>',raw[begin:end],re.S));depth=sum(b'<w:right w:val="single"' in c.group() and b'w14:paraId="'+a.encode()+b'"' not in c.group() for c in cs)
  expected=0 if a==discharge else 1;assert depth==expected,(a,depth,expected)
  geom.append(dict(anchor=a,expected=expected,actual=depth))
 with zipfile.ZipFile(out,'w') as b:
  b.comment=z.comment
  for i in z.infolist():b.writestr(copy.copy(i),raw if i.filename=='word/document.xml' else z.read(i.filename))
 with zipfile.ZipFile(out) as b:assert all(b.read(i)==z.read(i) for i in z.namelist() if i!='word/document.xml')
 for r in rows:
  if 'first' not in r:continue
  a=r['anchor'];m=re.search(rb'<w:p\b[^>]*w14:paraId="'+a.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S);t=''.join(html.unescape(v.decode()) for v in re.findall(rb'<w:t(?:\s[^>]*)?>(.*?)</w:t>',m.group(),re.S));assert t==r[r['selected_side']],a
patch=dict(format='anchored_raw_ooxml_reversible_v1',part='word/document.xml',base_sha256=sha(base.read_bytes()),candidate_sha256=sha(out.read_bytes()),base_xml_sha256=sha(before),candidate_xml_sha256=sha(raw),edits=edits,status='isolated generic necessity witness (not categorical absence of actual necessary being); no main, proof scope and source/model checks required before publication')
json.dump(dict(patch=patch,geometry=geom,rows=rows,retained=retained,inverse_exact=True,all_other_parts_exact=True),open(reportfile,'w'),ensure_ascii=False,separators=(',',':'))
print(patch['candidate_sha256'],len(edits),len(geom),'inverse exact')
