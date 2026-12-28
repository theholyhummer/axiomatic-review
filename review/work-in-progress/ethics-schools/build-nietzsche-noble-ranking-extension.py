from pathlib import Path
from lxml import etree as E
from zipfile import ZipFile
from copy import deepcopy
import argparse,json,re,hashlib,gzip,base64
import continuous_fitch as cf
W=cf.W;P=cf.P;H=lambda v:hashlib.sha256(v).hexdigest()
a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);a.add_argument('--source-sha',required=True);a.add_argument('--output',type=Path,required=True);args=a.parse_args()
assert H(args.source.read_bytes())==args.source_sha
p=Path('ethics-schools-work');text=(p/'nietzsche-noble-ranking-extension-v2.md').read_text();locks=json.loads((p/'nietzsche-source-locks.json').read_text())
v4=(p/'nietzsche-v4.md').read_text();original=[re.sub(r'^#{1,3} ','',l) for l in v4.splitlines() if l.strip()]
blocks=[];g=None
for l in text.splitlines():
 if not l.strip() or l.startswith('# '):continue
 if l.startswith('## '):
  g=[];blocks.append(g)
  if not l.startswith('## ملحق اعتراضات'):g.append(('heading',l[3:]))
 elif re.match(r'^[٠-٩]+ ',l):g.append(('step',l))
 else:g.append(('objection',l))
assert [len(g) for g in blocks]==[13,12,2]
notes={8316:'نيتشه، ما وراء الخير والشر، §٢٦٠، في اجتماع النوعين في شخص واحد، وفي العطاء الذي يصدر عن وفرة القوة، وفضل العطاء في تقويم المقهور بحسب جهة دفع الشدة. وجينيالوجيا الأخلاق، المقالة الأولى، §١٠، في منشأ التقويمين.',8317:'نيتشه، جينيالوجيا الأخلاق، المقالة الثانية، §١٢، طبعة ترجمة هوراس ب. صمويل، ص٩١، في معيار التقدم بالاضمحلال الذي يرافق ازدياد القوة وبازدهار الضرب الأقوى ولو ذهبت لأجله الجماعة؛ وما وراء الخير والشر، §٢٦٠، في اختلاط نوعي التقويم.'}
with ZipFile(args.source) as z:
 raw=z.read('word/document.xml');fraw=z.read('word/footnotes.xml');root=E.fromstring(raw);body=root.find(W+'body');froot=E.fromstring(fraw);idx={q.get(P):q for q in root.iter(W+'p') if q.get(P)}
 for k,v in locks.items():assert cf.txt(idx[v['pid']])==v['text'],k
 for j,t in enumerate(original,1):assert cf.txt(idx['7D55%04X'%j])==t,j
 pairs=[('7D550065','7D550066'),('7D5500D7','7D5500D8'),('7D5500E9','18BD28BE')]
 for l,r in pairs:assert body.index(idx[r])==body.index(idx[l])+1,(l,r)
 assert not set(notes)&{int(n.get(W+'id')) for n in froot}
 templates={'heading':idx['7D550066'],'step':idx['7D550065'],'objection':idx['7D5500E9']}
 mark=next(x.getparent() for x in root.iter(W+'footnoteReference'));oldnote=next(x for x in reversed(froot) if int(x.get(W+'id'))>0)
 nn=[]
 for k,t in notes.items():
  note=deepcopy(oldnote);note.set(W+'id',str(k));pp=note.find(W+'p')
  for el in list(note):
   if el is not pp:note.remove(el)
  for el in list(pp):
   if el.tag==W+'pPr' or el.find('.//'+W+'footnoteRef') is not None:continue
   pp.remove(el)
  for key in list(pp.attrib):
   if 'paraId' in key or 'textId' in key:del pp.attrib[key]
  pr=pp.find(W+'pPr');cf.prop(pr,'keepLines',val=1);cf.order(pr,cf.PO)
  rr=E.SubElement(pp,W+'r');rp=E.SubElement(rr,W+'rPr');cf.sub(rp,'rFonts',ascii='Traditional Arabic',hAnsi='Traditional Arabic',cs='Traditional Arabic',eastAsia='Traditional Arabic');cf.sub(rp,'rtl',val=1);cf.sub(rp,'sz',val=24);cf.sub(rp,'szCs',val=24);tx=E.SubElement(rr,W+'t');tx.set('{http://www.w3.org/XML/1998/namespace}space','preserve');tx.text=' '+t;nn.append(note)
 counter=0x100;rows=[];frags=[];geometry=[]
 for bi,g in enumerate(blocks):
  local=E.Element(W+'body',nsmap=root.nsmap);outs=[];scope={}
  for kind,t in g:
   k='7D55%04X'%counter;counter+=1;assert k not in idx
   q=deepcopy(templates[kind]);q.set(P,k)
   for key in list(q.attrib):
    if 'textId' in key:q.set(key,'77777777')
   pr=q.find(W+'pPr')
   for el in list(q):
    if el is not pr:q.remove(el)
   rr=deepcopy(next(x for x in templates[kind].iter(W+'r') if x.find(W+'t') is not None));rp=rr.find(W+'rPr')
   for el in list(rr):
    if el is not rp:rr.remove(el)
   for el in list(rp):
    if el.tag==W+'rStyle':rp.remove(el)
   for n in ['b','bCs']:cf.prop(rp,n,val=1 if kind=='heading' else 0)
   E.SubElement(rr,W+'t').text=t;q.append(rr)
   if kind=='heading':cf.prop(pr,'keepNext',val=1);cf.prop(pr,'keepLines',val=1)
   elif kind=='objection':cf.prop(pr,'jc',val='both');cf.prop(pr,'bidi',val=1)
   else:cf.text_format(q)
   ft=8316 if bi==0 and kind=='step' and t.startswith('١ ') else 8317 if bi==2 and t.startswith('اعتراض ع') else None
   if ft:
    mr=deepcopy(mark);mr.find('.//'+W+'footnoteReference').set(W+'id',str(ft));q.append(mr)
   cf.order(pr,cf.PO);local.append(q);rows.append({'pid':k,'text':t,'kind':kind,'footnote':ft,'sha256':H(t.encode())})
   if kind=='step':outs.append(q)
  plan=[[(4,7),(10,12)],[(5,9)],[]][bi];depth={};starts=set();run=[];runs=[]
  for j,q in enumerate(outs,1):
   k=q.get(P);assert int(re.match(r'^([٠-٩]+) ',cf.txt(q))[1].translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')))==j
   active=[(aa,bb) for aa,bb in plan if aa<=j<bb];scope[k]={'number':j,'depth':len(active),'opening':any(aa==j for aa,bb in active),'scopes':active}
   if active:
    depth[k]=len(active);run.append(q)
    if any(aa==j for aa,bb in active):starts.add(k)
   elif run:runs.append(run);run=[]
  if run:runs.append(run)
  for rg in runs:
   tbl=cf.make_grid(local,rg,depth,starts,8640);tbl.find(W+'tblPr/'+W+'tblCaption').set(W+'val','NietzscheFitchExtension')
  for k,v in scope.items():
   q=next(el for el in local.iter(W+'p') if el.get(P)==k);tr=q.getparent().getparent() if q.getparent().tag==W+'tc' else None
   if v['depth']:
    assert tr is not None;cs=tr.findall(W+'tc');assert len(cs)==v['depth']+1;assert all(c.find(W+'tcPr/'+W+'tcBorders/'+W+'right').get(W+'val')=='single' for c in cs[:-1]);assert (cs[-1].find(W+'tcPr/'+W+'tcBorders/'+W+'bottom').get(W+'val')=='single')==v['opening']
   else:assert tr is None
  geometry.append({'intervals':plan,'rows':scope});frags.append(b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in local))
 def get(k):
  r=list(re.finditer(rb'<w:p(?=[ >])[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S));assert len(r)==1;return r[0].group()
 positions=[]
 for (l,r),fpart in zip(pairs,frags):
  b=get(l);pos=raw.index(b)+len(b);assert raw[pos:].lstrip().startswith(get(r));positions.append((pos,fpart))
 newraw=raw
 for pos,part in reversed(positions):newraw=newraw[:pos]+part+newraw[pos:]
 inverse=newraw
 offset=0
 for pos,part in positions:
  fixed=pos # prior fragments already removed in ascending order
  assert inverse[fixed:fixed+len(part)]==part
  inverse=inverse[:fixed]+inverse[fixed+len(part):]
 assert inverse==raw
 foot=b''.join(E.tostring(n,encoding='UTF-8',with_tail=False) for n in nn);fp=fraw.rindex(b'</w:footnotes>');newf=fraw[:fp]+foot+fraw[fp:];assert newf[:fp]+newf[fp+len(foot):]==fraw
 xroot=E.fromstring(newraw);E.fromstring(newf)
 act=[(q.get(P),cf.txt(q)) for q in xroot.iter(W+'p') if q.get(P) in {v['pid'] for v in rows}];assert act==[(v['pid'],v['text']) for v in rows]
 with ZipFile(args.output,'w') as out:
  for item in z.infolist():out.writestr(deepcopy(item),newraw if item.filename=='word/document.xml' else newf if item.filename=='word/footnotes.xml' else z.read(item.filename))
 with ZipFile(args.output) as out:assert all(out.read(k)==z.read(k) for k in z.namelist() if k not in ('word/document.xml','word/footnotes.xml'))
 report={'state':'isolated Nietzsche additional ranking extension','source_sha':args.source_sha,'candidate_sha':H(args.output.read_bytes()),'rows':rows,'geometry':geometry,'notes':notes,'inverse_exact':True,'old_document_sha':H(raw),'new_document_sha':H(newraw),'old_footnotes_sha':H(fraw),'new_footnotes_sha':H(newf),'fragments':[{'after':a,'before':b,'gzip_b64':base64.b64encode(gzip.compress(f,mtime=0)).decode()} for (a,b),f in zip(pairs,frags)],'footnote_fragment_gzip_b64':base64.b64encode(gzip.compress(foot,mtime=0)).decode()}
 (p/'nietzsche-rank-extension-native-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2))
 print(report['candidate_sha'],len(rows),len(notes))
