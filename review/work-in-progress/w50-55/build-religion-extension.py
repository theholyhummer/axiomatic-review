from pathlib import Path
from lxml import etree as E
from zipfile import ZipFile
from copy import deepcopy
import argparse, json, hashlib, re
p=argparse.ArgumentParser();p.add_argument('--base',required=True);p.add_argument('--pack',required=True);p.add_argument('--output',required=True);a=p.parse_args()
src=Path(a.base);dest=Path(a.output);pack=json.loads(Path(a.pack).read_text());assert src.resolve()!=dest.resolve() and not dest.exists()
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';P='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';H=lambda x:hashlib.sha256(x).hexdigest()
def txt(q):return ''.join(x.text or '' for x in q.iter(W+'t'))
def get(raw,k):
 m=list(re.finditer(rb'<w:p(?=[ >])[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S));assert len(m)==1,(k,len(m));return m[0]
def prop(pr,k,v):
 e=pr.find(W+k)
 if e is None:e=E.SubElement(pr,W+k)
 e.set(W+'val',str(v))
with ZipFile(src) as z:
 raw=z.read('word/document.xml');fraw=z.read('word/footnotes.xml');root=E.fromstring(raw);froot=E.fromstring(fraw);body=root.find(W+'body');idx={q.get(P):q for q in root.iter(W+'p') if q.get(P)}
 for k,v in pack['source_locks'].items():assert H(txt(idx[k]).encode())==v['text_sha'],(k,txt(idx[k]))
 for k,v in pack['guards'].items():assert H(txt(idx[k]).encode())==v['before'] or txt(idx[k])==v.get('after_text'),(k,txt(idx[k]))
 # exact native neighboring anchors, excludes SDT proof explanation
 for x,y in [('09608797','6FBE910D'),('7ED21654','64051786')]:assert body.index(idx[y])==body.index(idx[x])+1,(x,y)
 templates={'H':'5053743E','SH':'5053743E','P':'1B231876','T':'4F81B86F','M':'4FFE8E50','S':'7ED21654','O':'29183DB6','A':'61A60531'}
 mark=next(x.getparent() for x in root.iter(W+'footnoteReference'));oldnote=next(x for x in reversed(froot) if int(x.get(W+'id'))>0);nmax=max(int(x.get(W+'id')) for x in froot)
 note_ids={int(k):nmax+i for i,k in enumerate(pack['notes'],1)};nn=[];groups=[[],[],[]];rows=[]
 for i,entry in enumerate(pack['rows'],1):
  kind=entry['kind'];t=entry['text'];k=f'7D73{i:04X}';assert k not in idx
  temp=idx[templates[kind]];q=deepcopy(temp);q.set(P,k)
  for attr in list(q.attrib):
   if 'textId' in attr:q.set(attr,'77777777')
  pr=q.find(W+'pPr');assert pr is not None
  for node in list(q):
   if node is not pr:q.remove(node)
  for node in list(pr):
   if node.tag in (W+'numPr',W+'pageBreakBefore',W+'sectPr'):pr.remove(node)
  prop(pr,'bidi',1);prop(pr,'jc','right' if kind in ('H','SH') else 'both');prop(pr,'keepNext',1 if kind in ('H','SH') else 0);prop(pr,'keepLines',1)
  tr=next(x for x in temp.iter(W+'r') if x.find(W+'t') is not None);r=deepcopy(tr);rp=r.find(W+'rPr')
  if rp is None:rp=E.SubElement(r,W+'rPr')
  for x in list(r):
   if x is not rp:r.remove(x)
  for x in list(rp):
   if x.tag in (W+'rStyle',W+'vertAlign'):rp.remove(x)
  prop(rp,'b',1 if kind in ('H','SH') else 0);prop(rp,'bCs',1 if kind in ('H','SH') else 0);prop(rp,'rtl',1)
  E.SubElement(r,W+'t').text=t;q.append(r)
  if i in note_ids:
   n=note_ids[i];mr=deepcopy(mark);mr.find('.//'+W+'footnoteReference').set(W+'id',str(n));q.append(mr)
   note=deepcopy(oldnote);note.set(W+'id',str(n));pp=note.find(W+'p')
   for x in list(note):
    if x is not pp:note.remove(x)
   for x in list(pp):
    if x.tag==W+'pPr' or x.find('.//'+W+'footnoteRef') is not None:continue
    pp.remove(x)
   for attr in list(pp.attrib):
    if 'paraId' in attr or 'textId' in attr:del pp.attrib[attr]
   nr=E.SubElement(pp,W+'r');np=E.SubElement(nr,W+'rPr');prop(np,'rtl',1);prop(np,'sz',24);prop(np,'szCs',24);E.SubElement(nr,W+'t').text=' '+pack['notes'][str(i)];nn.append(note)
  # two ordinary prelude paragraphs; new formal after step26; last appendices after existing H
  g=0 if i in (2,3) else 2 if i>=58 else 1
  groups[g].append(q);rows.append({'pid':k,'kind':kind,'text':t,'footnote':note_ids.get(i),'sha256':H(t.encode()),'group':g})
 assert [len(x) for x in groups]==[2,55,12]
 anchors=[(get(raw,'6FBE910D').start(),groups[0]),(get(raw,'64051786').start(),groups[1]),(get(raw,'61A60531').end(),groups[2])]
 frags=[(pos,b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in g)) for pos,g in anchors]
 newraw=raw
 for pos,frag in reversed(frags):newraw=newraw[:pos]+frag+newraw[pos:]
 restored=newraw
 for pos,frag in frags:assert restored[pos:pos+len(frag)]==frag;restored=restored[:pos]+restored[pos+len(frag):]
 assert restored==raw
 fnpart=b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in nn);fpos=fraw.rindex(b'</w:footnotes>');newf=fraw[:fpos]+fnpart+fraw[fpos:];assert newf[:fpos]+newf[fpos+len(fnpart):]==fraw
 outroot=E.fromstring(newraw);E.fromstring(newf)
 got={q.get(P):txt(q) for q in outroot.iter(W+'p') if q.get(P)};assert all(got[x['pid']]==x['text'] for x in rows)
 with ZipFile(dest,'w') as out:
  for item in z.infolist():out.writestr(deepcopy(item),newraw if item.filename=='word/document.xml' else newf if item.filename=='word/footnotes.xml' else z.read(item.filename))
 with ZipFile(dest) as out:assert all(out.read(k)==z.read(k) for k in z.namelist() if k not in ('word/document.xml','word/footnotes.xml'))
 report={'candidate_sha':H(dest.read_bytes()),'inverse_exact':True,'source_locks':list(pack['source_locks']),'rows':rows,'notes':note_ids,'other_zip_parts_exact':True,'steps':33,'held_global_claim':True}
 Path(str(dest)+'.report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));Path(str(dest)+'.models.json').write_text(json.dumps([{'pid':x['pid'],'text':x['text']} for x in rows]+[{'pid':'fn-'+str(note_ids[int(k)]),'text':v} for k,v in pack['notes'].items()],ensure_ascii=False))
 print(report['candidate_sha'],len(rows),len(nn))
