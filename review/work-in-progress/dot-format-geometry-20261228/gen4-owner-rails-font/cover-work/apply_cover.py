from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import hashlib,sys,posixpath,re,json,io,copy
from PIL import Image
base,new,out=map(Path,sys.argv[1:4])
assert base!=out and out!=new
data=new.read_bytes()
assert hashlib.sha256(data).hexdigest()=='95db3a62716f59b7217ff18fcb64f1f8c670d691bd1ad243bc12280d4e25100b'
img=Image.open(io.BytesIO(data)); assert img.format=='JPEG' and img.size==(1024,1536)
N={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','wp':'http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing','a':'http://schemas.openxmlformats.org/drawingml/2006/main','r':'http://schemas.openxmlformats.org/officeDocument/2006/relationships'}
with ZipFile(base) as z:
 doc=z.read('word/document.xml')
 # Parse only the actual first body block; stream all native relationship uses.
 import xml.parsers.expat
 xp=xml.parsers.expat.ParserCreate(namespace_separator="|"); depth=0; body_depth=None; first_start=None; first_end=None; embed_counts={}
 def start(name,attrs):
  global depth,body_depth,first_start
  i=xp.CurrentByteIndex
  if name==N['w']+'|body' and body_depth is None:body_depth=depth
  elif body_depth is not None and depth==body_depth+1 and first_start is None:first_start=i
  ek=N['r']+'|embed'
  if ek in attrs:embed_counts[attrs[ek]]=embed_counts.get(attrs[ek],0)+1
  depth+=1
 def end(name):
  global depth,first_end
  depth-=1;i=xp.CurrentByteIndex
  if body_depth is not None and depth==body_depth+1 and first_start is not None and first_end is None:first_end=doc.index(b'>',i)+1 if doc[i:i+2]==b'</' else i
 xp.StartElementHandler=start;xp.EndElementHandler=end;xp.Parse(doc,True)
 assert first_start and first_end
 body_pos=doc.index(b'<w:body');root_open=doc[:body_pos]; p=E.fromstring(root_open+b'<w:body>'+doc[first_start:first_end]+b'</w:body></w:document>').find('w:body',N)[0]
 assert p.tag=='{'+N['w']+'}p' and not p.xpath('.//w:t/text()',namespaces=N)
 ids=p.xpath('.//a:blip/@r:embed',namespaces=N); assert len(ids)==1
 rid=ids[0]
 assert embed_counts[rid]==1
 sect=p.find('.//w:sectPr',N); assert sect is not None
 sz=sect.find('w:pgSz',N); mar=sect.find('w:pgMar',N)
 assert all(sz.get('{'+N['w']+'}'+k)==v for k,v in {'w':'10080','h':'15120'}.items())
 assert all(mar.get('{'+N['w']+'}'+k)=='0' for k in ('top','bottom','left','right','header','footer'))
 a=p.find('.//wp:anchor',N); assert a is not None
 assert a.xpath('.//wp:posOffset/text()',namespaces=N)==['0','0']
 for ax in ('positionH','positionV'): assert a.find('wp:'+ax,N).get('relativeFrom')=='page'
 ext=a.find('wp:extent',N); assert ext.get('cx')=='6400800' and ext.get('cy')=='9601200'
 assert p.xpath('.//a:xfrm/a:ext/@cx|.//a:xfrm/a:ext/@cy',namespaces=N)==['6400800','9601200']
 relfile='word/_rels/document.xml.rels'; rel=z.read(relfile); links=E.fromstring(rel)
 link=[l for l in links if l.get('Id')==rid]; assert len(link)==1
 target=link[0].get('Target'); old=posixpath.normpath(posixpath.join('word',target))
 assert sum(v.get('Target')==target for v in links)==1
 oldbytes=z.read(old)
 changed={}
 if target.lower().endswith(('.jpg','.jpeg')):
  assert oldbytes[:2]==b'\xff\xd8'
  changed[old]=data
 else:
  assert target.lower().endswith('.png')
  dest='media/owner-cover-20261228-final.jpg'
  assert dest.encode() not in rel
  # exact one relationship, already checked unique target
  assert rel.count(('Target="'+target+'"').encode())==1
  changed[relfile]=rel.replace(('Target="'+target+'"').encode(),('Target="'+dest+'"').encode(),1)
  changed['word/'+dest]=data
  ct=z.read('[Content_Types].xml')
  types=E.fromstring(ct)
  matches=[n for n in types if n.get('Extension','').lower()=='jpg']
  if not matches:
   assert b'</Types>' in ct
   changed['[Content_Types].xml']=ct.replace(b'</Types>',b'<Default Extension="jpg" ContentType="image/jpeg"/></Types>',1)
  else: assert matches[0].get('ContentType')=='image/jpeg'
 with ZipFile(out,'w') as w:
  for i in z.infolist(): w.writestr(copy.copy(i),changed.get(i.filename,z.read(i)))
  for name,b in changed.items():
   if name not in z.namelist(): w.writestr(name,b)
 with ZipFile(out) as w:
  assert w.testzip() is None
  diffs=sorted(name for name in set(w.namelist())|set(z.namelist()) if name not in z.namelist() or name not in w.namelist() or z.read(name)!=w.read(name))
  assert diffs==sorted(changed)
  assert all(w.read(n)==v for n,v in changed.items())
  assert w.read('word/document.xml')==doc
  print(json.dumps({'input':str(base),'output':str(out),'old_cover_part':old,'old_cover_sha256':hashlib.sha256(oldbytes).hexdigest(),'new_cover_sha256':hashlib.sha256(data).hexdigest(),'modified_package_parts':diffs,'preserved_parts':len(z.namelist())-len(set(diffs)&set(z.namelist())),'anchor_page_size_twips':[10080,15120],'image_size_px':img.size,'body_xml_unchanged':True,'source_SHA256':hashlib.sha256(base.read_bytes()).hexdigest(),'candidate_SHA256':hashlib.sha256(out.read_bytes()).hexdigest()},indent=2))
