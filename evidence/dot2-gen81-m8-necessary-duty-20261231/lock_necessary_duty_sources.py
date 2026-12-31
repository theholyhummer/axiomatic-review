import json,hashlib
from zipfile import ZipFile
from lxml import etree
root='recovery/GEN80/restore/'
paths=[root+'D1-GEN80-basis/01-CANONICAL-CURRENT-GEN80.docx',root+'D2-current/01-D2-CURRENT-GEN81.docx']
ns={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
key='{'+ns['w14']+'}paraId'
wkey='{'+ns['w']+'}id'
def sha(data): return hashlib.sha256(data).hexdigest()
def tx(p): return ''.join(p.xpath('.//w:t/text()',namespaces=ns))
def fs(p): return sorted(set(j.get(wkey) for j in p.xpath('.//w:footnoteReference',namespaces=ns)))
def parse(path):
 z=ZipFile(path); d=etree.fromstring(z.read('word/document.xml')); notes=etree.fromstring(z.read('word/footnotes.xml'))
 ps=d.xpath('//w:p',namespaces=ns); idx={p.get(key):i for i,p in enumerate(ps) if p.get(key)}
 return z,ps,idx,{f.get(wkey):f for f in notes.xpath('//w:footnote',namespaces=ns)}
def xmlhash(p):return sha(etree.tostring(p,method='c14n',exclusive=True,with_comments=False))
def item(ps,i):
 p=ps[i]; return [i,sha(tx(p).encode()),xmlhash(p),sha('\n'.join(tx(k) for k in ps[max(0,i-2):i+3]).encode()),fs(p)]
ranges=[(632,665),(1130,1185),(2770,2815),(3204,3244),(3280,3373),(3645,3672),(5181,5255),(5910,5942),(6016,6088),(6704,6768),(6848,6905),(7090,7188),(7235,7390),(7570,7685),(7850,7899),(7949,7951)]
z0,p0,i0,n0=parse(paths[0]);z1,p1,i1,n1=parse(paths[1]);ids=sorted(set(p1[i].get(key) for a,b in ranges for i in range(a,b+1) if p1[i].get(key)),key=lambda k:i1[k])
rows=[];refs=set();diff=[]
for k in ids:
 v1=item(p1,i1[k]);refs.update(v1[-1]);v0=item(p0,i0[k]) if k in i0 else None
 if v0 is None:
  diff.append(k); rows.append([k,None,v1]); continue
 refs.update(v0[-1])
 if v0[1:]!=v1[1:]:diff.append(k)
 rows.append([k,v0[0],v1[0],v1[1],v1[2],v1[3],v1[4]] if v0[1:]==v1[1:] else [k,v0,v1])
notes=[]
for k in sorted(refs,key=int):
 x0=n0.get(k);x1=n1.get(k);v0=[sha(tx(x0).encode()),xmlhash(x0)] if x0 is not None else None;v1=[sha(tx(x1).encode()),xmlhash(x1)] if x1 is not None else None
 notes.append([k,*v1] if v0==v1 else [k,v0,v1])
gov={f:sha(open(root+f,'rb').read()) for f in ['AGENTS-main.md','SHIFT_HANDOFF-main.md']}
print(json.dumps({'schema':'D2 exact native source receipt v1; each equal row [paraId,index80,index81,textSHA,exclusiveC14NSHA,contextSHA(+/-2 paragraphs),footnoteRefs]; otherwise both native rows; notes equal [id,textSHA,xmlSHA] else both','word_sha256':[sha(open(x,'rb').read()) for x in paths],'governance':gov,'ranges_gen81_inclusive':ranges,'rows_count':len(rows),'notes_count':len(notes),'different_rows':diff,'rows':rows,'notes':notes},ensure_ascii=False,separators=(',',':')))