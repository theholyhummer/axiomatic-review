from pathlib import Path
from lxml import etree as E
from zipfile import ZipFile
from copy import deepcopy
import json,re,hashlib,gzip,base64,argparse
import continuous_fitch as cf
p=Path('theological-causality-work')
a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);a.add_argument('--source-sha',required=True);a.add_argument('--output',type=Path,required=True);args=a.parse_args()
src=args.source;dst=args.output;W=cf.W;P=cf.P;H=lambda b:hashlib.sha256(b).hexdigest();text=(p/'theological-causality-v5-combined.md').read_text();assert H(src.read_bytes())==args.source_sha
# Source must include exact taxonomy tail 7ACB003D and W22 adjacency; all 33 earlier source anchors must match. For cumulative rebase choose exact source SHA; do not relax locks.

def get(raw,k):
 a=list(re.finditer(rb'<w:p(?=[ >])[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S));assert len(a)==1,(k,len(a));return a[0].group()
with ZipFile(src) as z:
 raw=z.read('word/document.xml');fraw=z.read('word/footnotes.xml');root=E.fromstring(raw);body=root.find(W+'body');idx={q.get(P):q for q in root.iter(W+'p') if q.get(P)};froot=E.fromstring(fraw)
 assert body.index(idx['6F59C7AC'])==body.index(idx['7ACB003D'])+1
 source_locks=json.loads((p/'source-locks.json').read_text());anchors=source_locks['locks'];assert all(H(cf.txt(idx[k]).encode())==v['sha256'] for k,v in source_locks['near'].items())
 for k,v in anchors.items():assert cf.txt(idx[v['pid']])==v['text'],k
 templates={'title':idx['09608797'],'heading':idx['5053743E'],'prose':idx['1B231876'],'step':idx['3770E2A9'],'objection':idx['1EAB988B']}
 mark=next(x.getparent() for x in root.iter(W+'footnoteReference'));oldnote=next(x for x in reversed(froot) if int(x.get(W+'id'))>0)
 notes={int(k):v for k,v in json.loads((p/'causality-native-notes.json').read_text()).items()}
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
  counter+=1;k=f'7D60{counter:04X}';assert k not in idx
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
   ft=None
   if section=='المتن الداخلي':
    if subsection.startswith('المطلب الرابع') and t.startswith('٤ '):ft=8415
    elif subsection.startswith('المطلب الثامن') and t.startswith('٢ '):ft=8416
    elif subsection.startswith('المطلب الثاني عشر') and t.startswith('١ '):ft=8417
    elif subsection.startswith('المطلب الثالث عشر') and t.startswith('١ '):ft=8418
   group.append(add(t,'step',section+' / '+subsection,ft));continue
  finish()
  if section in ('التمهيد','تمهيد'):numpre+=1;add(t,'prose',section,8400+numpre)
  elif section.startswith('المباني المشتركة'):add(t,'prose',section)
  elif section.startswith('المقدمات الداخلية'):
   commitnum+=1;add(t,'step',section,8407+commitnum)
  elif section=='ملحق الاعتراضات':
   ft=8419 if t.startswith('اعتراض ر') else 8420 if t.startswith('اعتراض ش') else 8421 if t.startswith('اعتراض و') else 8422 if t.startswith('اعتراض هـ') else None
   add(t,'objection',section,ft)
  else:add(t,'step',section+' / '+subsection)
 finish();print('groups',[len(g) for g in groups]);assert [len(g) for g in groups]==[10,11,12,14,9,10,10,12,11,13,8,11,9,11,12,10,10,10,10,9,13,12,11,10,10,10];assert numpre==7 and commitnum==7 and len(rows)==378 and len(notes)==22;assert sorted(x['footnote'] for x in rows if x['footnote'])==sorted(notes)
 plans=[[[5,9]],[[4,5],[5,10]],[[4,5],[5,11]],[[5,7],[10,11],[11,12],[13,14]],[[5,8]],[[2,6]],[[3,9],[7,8],[8,9]],[[5,7],[7,11]],[[3,8]],[[3,7],[11,12],[12,13]],[[4,5],[5,7]],[[6,10]],[[4,8]],[[4,5],[5,10]],[[4,5],[5,11]],[[5,8]],[[4,10],[8,9],[9,10]],[[3,10]],[[1,5]],[[4,7]],[[3,7],[11,12],[12,13]],[[3,9]],[[4,9]],[[3,9]],[[4,10]],[[5,10]]]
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
   t=cf.make_grid(local,rg,depth,starts,8640);t.find(W+'tblPr/'+W+'tblCaption').set(W+'val','TheologicalCausalityFitch')
  for k,x in scope.items():
   q=next(r for r in local.iter(W+'p') if r.get(P)==k);tr=q.getparent().getparent() if q.getparent().tag==W+'tc' else None
   if x['depth']:
    assert tr is not None;c=tr.findall(W+'tc');assert len(c)==x['depth']+1;assert all(v.find(W+'tcPr/'+W+'tcBorders/'+W+'right').get(W+'val')=='single' for v in c[:-1]);assert (c[-1].find(W+'tcPr/'+W+'tcBorders/'+W+'bottom').get(W+'val')=='single')==x['opening']
   else:assert tr is None
  geometry.append({'intervals':plan,'rows':scope})
 assert [(q.get(P),cf.txt(q)) for q in local.iter(W+'p') if q.get(P)]==[(x['pid'],x['text']) for x in rows]
 fragment=b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in local);fpart=b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in nn);base=get(raw,'7ACB003D');pos=raw.index(base)+len(base);nxt=get(raw,'6F59C7AC');assert raw[pos:].lstrip().startswith(nxt);fpos=fraw.rindex(b'</w:footnotes>');newraw=raw[:pos]+fragment+raw[pos:];newf=fraw[:fpos]+fpart+fraw[fpos:];assert newraw[:pos]+newraw[pos+len(fragment):]==raw and newf[:fpos]+newf[fpos+len(fpart):]==fraw;E.fromstring(newraw);E.fromstring(newf)
 with ZipFile(dst,'w') as out:
  for item in z.infolist():out.writestr(deepcopy(item),newraw if item.filename=='word/document.xml' else newf if item.filename=='word/footnotes.xml' else z.read(item.filename))
 with ZipFile(dst) as out:assert all(out.read(k)==z.read(k) for k in z.namelist() if k not in ('word/document.xml','word/footnotes.xml'))
 audit={'state':'native isolated theological causality V5; primary Avicenna, Aquinas, Sadra, Leibniz, Descartes; 33 exact earlier authored anchors; holds: native models and visual pending; no inference from held categorical W20','source_sha':H(src.read_bytes()),'candidate_sha':H(dst.read_bytes()),'after':'7ACB003D','next':'6F59C7AC','old_document_sha':H(raw),'new_document_sha':H(newraw),'old_footnotes_sha':H(fraw),'new_footnotes_sha':H(newf),'inverse_exact':True,'other_zip_parts_exact':True,'rows':rows,'geometry':geometry,'new_notes':notes,'source_anchors':anchors,'primary_urls':['https://usul.ai/ar/t/shifa-ilahiyyat/21','https://dhadproject.org/books/ibn-sina-najat/21','https://newadvent.org/summa/1002.htm','https://newadvent.org/summa/1044.htm','https://usul.ai/t/mashacir/33','https://usul.ai/t/mashacir/38','https://en.wikisource.org/wiki/Monadology_%28Leibniz%2C_tr._Latta%29','https://en.wikisource.org/wiki/The_Philosophical_Works_of_Decartes/Volume_1/Meditations_on_First_Philosophy/Meditation_3','https://www.earlymoderntexts.com/assets/pdfs/descartes1642.pdf'],'fragment_gzip_b64':base64.b64encode(gzip.compress(fragment,mtime=0)).decode(),'footnotes_gzip_b64':base64.b64encode(gzip.compress(fpart,mtime=0)).decode()}
 (p/'causality-native-report.json').write_text(json.dumps(audit,ensure_ascii=False,indent=2));print({'candidate_sha':audit['candidate_sha'],'paragraphs':len(rows),'groups':len(groups),'proof_steps':sum(len(g) for g in groups),'rails':sum(x['depth']>0 for g in geometry for x in g['rows'].values()),'openings':sum(x['opening'] for g in geometry for x in g['rows'].values()),'notes':len(notes)})
