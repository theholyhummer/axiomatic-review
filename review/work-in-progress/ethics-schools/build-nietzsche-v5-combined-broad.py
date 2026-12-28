from pathlib import Path
from lxml import etree as E
from zipfile import ZipFile
from copy import deepcopy
import json,re,hashlib,gzip,base64,argparse
import continuous_fitch as cf
p=Path('ethics-schools-work')
a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);a.add_argument('--source-sha',required=True);a.add_argument('--output',type=Path,required=True);args=a.parse_args()
src=args.source;dst=args.output;W=cf.W;P=cf.P;H=lambda b:hashlib.sha256(b).hexdigest();text=(p/'nietzsche-v5-combined.md').read_text();assert H(src.read_bytes())==args.source_sha
# Source must be the authorized cumulative broad with all ethics units through care and W56/W57.
# The isolated care ancestor lacks W56/W57; its SHA is never accepted by weakening anchors.

def get(raw,k):
 a=list(re.finditer(rb'<w:p(?=[ >])[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S));assert len(a)==1,(k,len(a));return a[0].group()
with ZipFile(src) as z:
 raw=z.read('word/document.xml');fraw=z.read('word/footnotes.xml');root=E.fromstring(raw);body=root.find(W+'body');idx={q.get(P):q for q in root.iter(W+'p') if q.get(P)};froot=E.fromstring(fraw)
 assert body.index(idx['18BD28BE'])==body.index(idx['7D5400C0'])+1
 anchors=json.loads((p/'nietzsche-source-locks.json').read_text())
 for k,v in anchors.items():assert cf.txt(idx[v['pid']])==v['text'],k
 templates={'title':idx['09608797'],'heading':idx['5053743E'],'prose':idx['1B231876'],'step':idx['3770E2A9'],'objection':idx['1EAB988B']}
 mark=next(x.getparent() for x in root.iter(W+'footnoteReference'));oldnote=next(x for x in reversed(froot) if int(x.get(W+'id'))>0)
 notes={int(k):v for k,v in json.loads((p/'nietzsche-combined-notes.json').read_text()).items()}
 assert not set(notes)&{int(x.get(W+'id')) for x in froot};nn=[]
 for n,t in notes.items():
  q=deepcopy(oldnote);q.set(W+'id',str(n));pp=q.find(W+'p')
  for x in list(q):
   if x is not pp:q.remove(x)
  for x in list(pp):
   if x.tag==W+'pPr' or x.find('.//'+W+'footnoteRef') is not None:continue
   pp.remove(x)
  pr=pp.find(W+'pPr');cf.prop(pr,'keepLines',val=1);cf.order(pr,cf.PO)
  for k in list(pp.attrib):
   if 'paraId' in k or 'textId' in k:del pp.attrib[k]
  r=E.SubElement(pp,W+'r');rp=E.SubElement(r,W+'rPr');cf.sub(rp,'rFonts',ascii='Traditional Arabic',hAnsi='Traditional Arabic',cs='Traditional Arabic',eastAsia='Traditional Arabic');cf.sub(rp,'rtl',val=1);cf.sub(rp,'sz',val=24);cf.sub(rp,'szCs',val=24);tx=E.SubElement(r,W+'t');tx.set('{http://www.w3.org/XML/1998/namespace}space','preserve');tx.text=' '+t;nn.append(q)
 local=E.Element(W+'body',nsmap=root.nsmap);rows=[];counter=0
 def add(t,kind,section,foot=None):
  global counter
  counter+=1;k=f'7D55{counter:04X}';assert k not in idx
  q=deepcopy(templates[kind]);q.set(P,k)
  for a in list(q.attrib):
   if 'textId' in a:q.attrib[a]='77777777'
  pr=q.find(W+'pPr');
  for node in list(q):
   if node is not pr:q.remove(node)
  tr=next(x for x in templates[kind].iter(W+'r') if x.find(W+'t') is not None);r=deepcopy(tr);rp=r.find(W+'rPr')
  for x in list(r):
   if x is not rp:r.remove(x)
  for x in list(rp):
   if x.tag==W+'rStyle':rp.remove(x)
  for n in ['b','bCs']:cf.prop(rp,n,val=1 if kind in ('title','heading') else 0)
  E.SubElement(r,W+'t').text=t;q.append(r)
  if kind in ('title','heading'):cf.prop(pr,'keepNext',val=1);cf.prop(pr,'keepLines',val=1)
  elif kind in ('objection','prose'):cf.prop(pr,'jc',val='both');cf.prop(pr,'bidi',val=1)
  else:cf.text_format(q)
  if foot:
   mr=deepcopy(mark);mr.find('.//'+W+'footnoteReference').set(W+'id',str(foot));q.append(mr)
  cf.order(pr,cf.PO);local.append(q);rows.append({'pid':k,'kind':kind,'section':section,'text':t,'footnote':foot,'sha256':H(t.encode())});return q
 groups=[];group=[];section='title';subsection='';numpre=0;commitnum=0
 def finish():
  global group
  if group:groups.append(group);group=[]
 for t in text.splitlines():
  if not t.strip():continue
  if t.startswith('# '):finish();add(t[2:],'title','title');continue
  if t.startswith('## '):finish();section=t[3:];subsection='';add(section,'heading',section);continue
  if t.startswith('### '):finish();subsection=t[4:];add(subsection,'heading',section+' / '+subsection);continue
  if re.match(r'^[٠-٩]+ ',t):
   ft=8316 if section=='المتن الداخلي' and subsection.startswith('المطلب التاسع') and t.startswith('١ ') else None
   group.append(add(t,'step',section+' / '+subsection,ft));continue
  finish()
  if section in ('التمهيد','تمهيد'):numpre+=1;add(t,'prose',section,8300+numpre)
  elif section=='المصادرات المذهبية':
   commitnum+=1;add(t,'step',section,8309+commitnum)
  elif section=='ملحق الاعتراضات':add(t,'objection',section,8317 if t.startswith('اعتراض ع') else None)
  else:add(t,'step',section+' / '+subsection)
 finish();print('groups',[len(g) for g in groups]);assert [len(g) for g in groups]==[7,8,8,9,11,9,7,8,12,10,9,9,9,11,9,9,12,8,7,11];assert numpre==9 and commitnum==6 and len(rows)==260 and len(notes)==17;assert sorted(x['footnote'] for x in rows if x['footnote'])==sorted(notes)
 plans=[[[3,7]],[[3,7]],[[4,7],[7,8]],[[4,8],[8,9]],[[4,9],[7,8],[8,9]],[[3,9]],[[3,7]],[[4,7],[7,8]],[[4,7],[10,12]],[[5,8],[8,10]],[[4,9],[6,7],[7,8]],[[3,6]],[[3,8],[5,6],[6,7],[7,8]],[[4,9]],[[3,8]],[[3,6]],[[5,8],[8,10]],[[4,7]],[[4,7]],[[5,9]]]
 assert len(plans)==len(groups)
 geometry=[]
 for g,plan in zip(groups,plans):
  for a,b in plan:
   assert 1<=a<b<=len(g)+1
   for c,d in plan:assert not (a<c<b<d or c<a<d<b),(a,b,c,d)
  depth={};starts=set();run=[];runs=[];scope={}
  for j,q in enumerate(g,1):
   k=q.get(P);n=int(re.match(r'^([٠-٩]+) ',cf.txt(q))[1].translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')));assert n==j
   active=[(a,b) for a,b in plan if a<=j<b];scope[k]={'number':j,'depth':len(active),'opening':any(a==j for a,b in active),'scopes':active}
   if active:
    depth[k]=len(active);run.append(q)
    if any(a==j for a,b in active):starts.add(k)
   elif run:runs.append(run);run=[]
  if run:runs.append(run)
  for rg in runs:
   t=cf.make_grid(local,rg,depth,starts,8640);t.find(W+'tblPr/'+W+'tblCaption').set(W+'val','NietzscheFitch')
  for k,x in scope.items():
   q=next(r for r in local.iter(W+'p') if r.get(P)==k);tr=q.getparent().getparent() if q.getparent().tag==W+'tc' else None
   if x['depth']:
    assert tr is not None;c=tr.findall(W+'tc');assert len(c)==x['depth']+1;assert all(v.find(W+'tcPr/'+W+'tcBorders/'+W+'right').get(W+'val')=='single' for v in c[:-1]);assert (c[-1].find(W+'tcPr/'+W+'tcBorders/'+W+'bottom').get(W+'val')=='single')==x['opening']
   else:assert tr is None
  geometry.append({'intervals':plan,'rows':scope})
 assert [(q.get(P),cf.txt(q)) for q in local.iter(W+'p') if q.get(P)]==[(x['pid'],x['text']) for x in rows]
 fragment=b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in local);fpart=b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in nn);base=get(raw,'7D5400C0');pos=raw.index(base)+len(base);nxt=get(raw,'18BD28BE');assert raw[pos:].lstrip().startswith(nxt);fpos=fraw.rindex(b'</w:footnotes>');newraw=raw[:pos]+fragment+raw[pos:];newf=fraw[:fpos]+fpart+fraw[fpos:];assert newraw[:pos]+newraw[pos+len(fragment):]==raw and newf[:fpos]+newf[fpos+len(fpart):]==fraw;E.fromstring(newraw);E.fromstring(newf)
 with ZipFile(dst,'w') as out:
  for item in z.infolist():out.writestr(deepcopy(item),newraw if item.filename=='word/document.xml' else newf if item.filename=='word/footnotes.xml' else z.read(item.filename))
 with ZipFile(dst) as out:assert all(out.read(k)==z.read(k) for k in z.namelist() if k not in ('word/document.xml','word/footnotes.xml'))
 audit={'state':'native isolated Nietzsche V5 combined; primary published corpus and modern author abstracts; 25 exact authored proof anchors; models and visual pending; source/proof scope caveats retained','source_sha':H(src.read_bytes()),'candidate_sha':H(dst.read_bytes()),'after':'7D5400C0','next':'18BD28BE','old_document_sha':H(raw),'new_document_sha':H(newraw),'old_footnotes_sha':H(fraw),'new_footnotes_sha':H(newf),'inverse_exact':True,'other_zip_parts_exact':True,'rows':rows,'geometry':geometry,'new_notes':notes,'source_anchors':anchors,'primary_urls':['https://www.publicappeal.org/library/nietzsche/Nietzsche_various/on_truth_and_lies.htm','https://www.gutenberg.org/files/4363/4363-h/4363-h.htm','https://www.gutenberg.org/files/52319/52319-h/52319-h.htm','https://www.gutenberg.org/cache/epub/52881/pg52881-images.html','https://www.publicappeal.org/library/nietzsche/Nietzsche_twilight_of_the_idols/the_twilight_of_the_Idols.htm','https://www.gutenberg.org/files/1998/1998-h/1998-h.htm','https://academic.oup.com/book/8430','https://www.tcd.ie/law/2020.21/NIETZSCHE%20OUP%20Handbook%20Moral%20Psychology%20final%202020.pdf','https://doi.org/10.5325/jnietstud.49.1.0003','https://doi.org/10.1093/oxfordhb/9780199534647.013.0031'],'fragment_gzip_b64':base64.b64encode(gzip.compress(fragment,mtime=0)).decode(),'footnotes_gzip_b64':base64.b64encode(gzip.compress(fpart,mtime=0)).decode()}
 (p/'nietzsche-native-report.json').write_text(json.dumps(audit,ensure_ascii=False,indent=2));print({'candidate_sha':audit['candidate_sha'],'paragraphs':len(rows),'groups':len(groups),'proof_steps':sum(len(g) for g in groups),'rails':sum(x['depth']>0 for g in geometry for x in g['rows'].values()),'openings':sum(x['opening'] for g in geometry for x in g['rows'].values()),'notes':len(notes)})
