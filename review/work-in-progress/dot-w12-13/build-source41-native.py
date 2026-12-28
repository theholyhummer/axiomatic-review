#!/usr/bin/env python3
import argparse,copy,hashlib,json,re,html
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
p=argparse.ArgumentParser();p.add_argument('--base',required=True);p.add_argument('--output',required=True);a=p.parse_args()
src=Path(a.base);dest=Path(a.output);assert src.resolve()!=dest.resolve() and not dest.exists()
D=Path(__file__).parent;pack=json.loads((D/'recovery-source-specific-objections-41-rows.json').read_text());locks=json.loads((D/'recovery-new41-book-locks.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
accepted={'4ec686532fc123ae6c7d462d2bc53def7dd8157e667d111779931b12b4a53559','eb919e63a94a4d9f641b02912ed1060fcc45e98d8e12828b5369bdb227d4c063'};assert sha(src.read_bytes()) in accepted
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';P='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';T='{http://schemas.microsoft.com/office/word/2010/wordml}textId'
X='{http://www.w3.org/XML/1998/namespace}space'
def text(q):return ''.join(x.text or '' for x in q.iter(W+'t'))
def rawpara(doc,k):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',doc,re.S);assert m,k;return m
with ZipFile(src) as z:
 doc=z.read('word/document.xml');foot=z.read('word/footnotes.xml');root=E.fromstring(doc,parser=E.XMLParser(huge_tree=True));fn=E.fromstring(foot,parser=E.XMLParser(huge_tree=True));body=root.find(W+'body')
 by={q.get(P):q for q in root.iter(W+'p') if q.get(P)};used=set(by)|{q.get(P) for q in fn.iter(W+'p') if q.get(P)}
 for k,v in locks.items():assert k in by and sha(text(by[k]).encode())==v['text_sha256'],k
 assert by['7798D16D'].getnext() is by['3CA73550']
 assert by['3653FC5B'].getnext() is by['1A5270C1'] and not text(by['1A5270C1']).strip() and by['1A5270C1'].getnext() is by['76E90180']
 templates={'H':'3D956C1D','P':'5A3D8ED8','SH':'4F515805','M':'5B121EE5','T':'454233B5','S':'72DC4B80','O':'2DD18695','A':'2DD18695'}
 nid=max(int(q.get(W+'id')) for q in fn.findall(W+'footnote'))+1
 note_src=next(q for q in fn.findall(W+'footnote') if q.get(W+'id')=='62013')
 nr_src=next(q for q in root.iter(W+'r') if q.find(W+'footnoteReference') is not None)
 notes=[];docs=[];records=[];note_records=[]
 def alloc(k):
  i=sha(('W12-SOURCES-41:'+k).encode())[:8].upper();assert i not in used,i;used.add(i);return i
 def typ_text(line):
  typ,t=line.split('|',1);m=re.search(r' \[(N\d+)\]$',t);return typ,t[:m.start()] if m else t,m.group(1) if m else None
 def paragraph(line,tag,i,first):
  nonlocal_dummy=0
  global nid
  typ,t,note=typ_text(line);q=copy.deepcopy(by[templates[typ]])
  q.set(P,alloc(f'{tag}:{i}'));q.set(T,'77777777')
  rsrc=next(r for r in q.iter(W+'r') if text(r))
  rp=rsrc.find(W+'rPr')
  for c in list(q):
   if c.tag!=W+'pPr':q.remove(c)
  pr=q.find(W+'pPr')
  if typ in ('H','SH'):
   if pr is None:pr=E.Element(W+'pPr');q.insert(0,pr)
   for key in ('keepNext','keepLines'):
    el=pr.find(W+key)
    if el is None:el=E.SubElement(pr,W+key)
    el.set(W+'val','1')
  rr=E.SubElement(q,W+'r')
  if rp is not None:rr.append(copy.deepcopy(rp))
  tt=E.SubElement(rr,W+'t');tt.set(X,'preserve');tt.text=t
  if note:
   assert note in pack['notes']
   nn=copy.deepcopy(note_src);nn.set(W+'id',str(nid))
   np=nn.find(W+'p');assert np is not None and len(nn.findall(W+'p'))==1
   np.set(P,alloc(f'note:{tag}:{i}'));np.set(T,'77777777')
   nr=next(r for r in np.iter(W+'r') if r.find(W+'footnoteRef') is not None)
   rp2=next((r.find(W+'rPr') for r in np.iter(W+'r') if text(r)),None)
   for c in list(np):
    if c.tag!=W+'pPr' and c is not nr:np.remove(c)
   r2=E.SubElement(np,W+'r')
   if rp2 is not None:r2.append(copy.deepcopy(rp2))
   E.SubElement(r2,W+'t').text=' '+pack['notes'][note]
   notes.append(E.tostring(nn,encoding='utf-8'));note_records.append({'anchor':np.get(P),'note_id':nid,'text':text(np),'source':note})
   nr2=copy.deepcopy(nr_src);fr=nr2.find(W+'footnoteReference');fr.set(W+'id',str(nid));q.append(nr2)
   nid+=1
  records.append({'anchor':q.get(P),'kind':typ,'second':t,'first':first,'note':note})
  return E.tostring(q,encoding='utf-8')
 # Each formal step is a direct numbered deduction or same-row local hypothetical.
 # No continuing reductio rail is added to a case that has no persistent hypothesis.
 for tag,rows,firsts,before in [('appendix',pack['appendix_second'],pack['appendix_first'],'3CA73550'),('signal',pack['second'],pack['first'],'76E90180')]:
  paras=[]
  if tag=='appendix':
   for i,l in enumerate(rows):paras.append(paragraph(l,tag,i,typ_text(firsts[i])[1]))
  else:
   # 3 extra external premises + moved definition are not positional matches; preserve earlier independent full draft separately.
   for i,l in enumerate(rows):paras.append(paragraph(l,tag,i,None))
  at=rawpara(doc,before).start();docs.append((at,b''.join(paras)))
 assert len(records)==41 and len(notes)==6
 new=doc
 for at,ins in sorted(docs,reverse=True):new=new[:at]+ins+new[at:]
 back=new;shift=0
 for at,ins in sorted(docs):
  pos=at+shift;assert back[pos:pos+len(ins)]==ins;back=back[:pos]+back[pos+len(ins):]
 assert back==doc
 fins=b''.join(notes);fp=foot.rindex(b'</w:footnotes>');newfoot=foot[:fp]+fins+foot[fp:];assert newfoot[:fp]+newfoot[fp+len(fins):]==foot
 for data in (new,newfoot):E.fromstring(data,parser=E.XMLParser(huge_tree=True))
 rr=E.fromstring(new,parser=E.XMLParser(huge_tree=True));newby={q.get(P):q for q in rr.iter(W+'p') if q.get(P)}
 for row in records:assert text(newby[row['anchor']])==row['second'],row['anchor']
 with ZipFile(dest,'w') as out:
  out.comment=z.comment
  for fi in z.infolist():out.writestr(copy.copy(fi),new if fi.filename=='word/document.xml' else newfoot if fi.filename=='word/footnotes.xml' else z.read(fi.filename))
 with ZipFile(dest) as out:assert out.testzip() is None and all(out.read(k)==z.read(k) for k in z.namelist() if k not in ('word/document.xml','word/footnotes.xml'))
 report={'base_sha256':sha(src.read_bytes()),'candidate_sha256':sha(dest.read_bytes()),'document_before':sha(doc),'document_after':sha(new),'footnotes_before':sha(foot),'footnotes_after':sha(newfoot),'rows':records,'note_count':len(notes),'notes':note_records,'inverse_exact':True,'all_other_parts_exact':True,'blocks':[{'byte_pos':at,'sha256':sha(ins),'xml':ins.decode()} for at,ins in docs],'note_xml':fins.decode(),'first_signal_draft':pack['first']}
 (dest.parent/(dest.name+'.report.json')).write_text(json.dumps(report,ensure_ascii=False,indent=2))
 m=[{'anchor':r['anchor'],'text':r['second'],'version':'after'} for r in records]
 m += [{'anchor':r['anchor'],'text':r['first'],'version':'first'} for r in records if r['first']]
 m += [{'anchor':f'first-signal-{i}','text':typ_text(x)[1],'version':'first'} for i,x in enumerate(pack['first'])]
 m += [{'anchor':r['anchor'],'text':r['text'],'version':'after-footnote'} for r in note_records]
 (dest.parent/(dest.name+'.model-input.json')).write_text(json.dumps(m,ensure_ascii=False,indent=2))
 print(report['candidate_sha256'],report['document_after'],len(records),len(notes))
