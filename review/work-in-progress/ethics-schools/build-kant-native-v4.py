from pathlib import Path
from lxml import etree as E
from zipfile import ZipFile
from copy import deepcopy
import json,re,hashlib,gzip,base64
import continuous_fitch as cf
p=Path('ethics-schools-work');src=p/'ethics-zero-mill-native-v5.docx';dst=p/'ethics-kant-native-v4.docx';W=cf.W;P=cf.P;H=lambda b:hashlib.sha256(b).hexdigest();text=(p/'kant-ethics-v4.md').read_text();oldreport=json.loads((p/'native-report-v5.json').read_text());assert H(src.read_bytes())==oldreport['candidate_sha']
def get(raw,k):
 a=list(re.finditer(rb'<w:p(?=[ >])[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S));assert len(a)==1,(k,len(a));return a[0].group()
with ZipFile(src) as z:
 raw=z.read('word/document.xml');fraw=z.read('word/footnotes.xml');root=E.fromstring(raw);body=root.find(W+'body');idx={q.get(P):q for q in root.iter(W+'p') if q.get(P)};froot=E.fromstring(fraw)
 assert body.index(idx['18BD28BE'])==body.index(idx['7D4E0067'])+1
 anchors={k:v for k,v in json.loads((p/'ethics-zero-mill-v5.json').read_text())['anchor_text_lock'].items() if k in ('W47/1','W47/3','W47/6','W47/t1','W47/t3','W48/8','W52/3','W55/8')}
 anchors['W52/t2']={'pid':'30257C38','text':cf.txt(idx['30257C38']),'sha256':H(cf.txt(idx['30257C38']).encode())}
 for k,v in anchors.items():assert cf.txt(idx[v['pid']])==v['text'],k
 templates={'title':idx['09608797'],'heading':idx['5053743E'],'prose':idx['1B231876'],'step':idx['3770E2A9'],'objection':idx['1EAB988B']}
 mark=next(x.getparent() for x in root.iter(W+'footnoteReference'));oldnote=next(x for x in reversed(froot) if int(x.get(W+'id'))>0)
 notes={7701:'إيمانويل كانط، تأسيس ميتافيزيقا الأخلاق، طبعة الأكاديمية، المجلد الرابع، ص٤٠٠، في اختلاف القيمة الخلقية باختلاف مبدأ الإرادة؛ ص٤٢١، السطران ٧ و٨ في صيغة القانون؛ ص٤٢٩، السطران ١٠ و١١ في صيغة الإنسانية؛ ص٤٤٠، الأسطر ١٦–٢٠ في الاستقلال.',7702:'كانط، تأسيس، أك ٤:٤٥٠، الأسطر ١٨–٣٤ في شبهة الدور ومخرج الاعتبارين، وأك ٤:٤٥٣، الأسطر ٣١–٣٤، وأك ٤:٤٥٤، الأسطر ٦–١٥ في وجوب الموافقة. ونقد العقل العملي، أك ٥:٣١، الأسطر ٢٤–٣٣ في واقعة العقل، وأك ٥:٤٧، الأسطر ٢٧–٣٠ في إثبات الحرية من القانون.',7703:'كانط، تأسيس، أك ٤:٤٢١، الأسطر ١–٨. صيغة الأمر العام بعد إسقاط الشرط المقيد للوجوب بغاية مخصوصة؛ والأسطر ٩–١٣ في التفريق بين استخراج الواجبات وإثبات ثبوت الواجب.',7704:'كانط، تأسيس، أك ٤:٤٢٩، الأسطر ١–١٢، وحاشية الصفحة؛ يقرر قيمة الطبيعة العاقلة من حيث كونها غاية في ذاتها ويصرح باتخاذ الأصل هنا مصادرة.',7705:'كانط، تأسيس، أك ٤:٤٤٠، الأسطر ١٦–٣٢؛ حد الاستقلال ومبدأ اختيار ما يصلح للعموم، وتمييز تحقق الأمر عن تحليل مفاهيمه.',7706:'كانط، تأسيس، أك ٤:٤٤٨، الأسطر ٤–٢٢ وحاشية الصفحة، في فكرة الحرية من جهة الفعل ومقدار دلالتها العملية، مع التمييز من إثبات الحرية من الوجه النظري.',7707:'كانط، تأسيس، أك ٤:٤٥٠، الأسطر ٢٣–٢٩ في تبادل مفهومي الحرية والتشريع؛ أك ٤:٤٥٣، الأسطر ١٧–٣٤، وأك ٤:٤٥٤، الأسطر ١–١٥ في جهة عالم الفهم بالنسبة إلى الفاعل من جهة الحس.',7708:'كانط، نقد العقل العملي، أك ٥:٢٩، الأسطر ٢٤–٣٤، وأك ٥:٣١، الأسطر ٢٤–٣٣، وأك ٥:٤٧، الأسطر ١٢–٣٠؛ ترتيب المعرفة العملية من القانون إلى الحرية وواقعة العقل.'}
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
  counter+=1;k=f'7D4F{counter:04X}';assert k not in idx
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
 groups=[];group=[];section='title';numpre=0
 def finish():
  global group
  if group:groups.append(group);group=[]
 for t in text.splitlines():
  if not t.strip():continue
  if t.startswith('# '):finish();add(t[2:],'title','title');continue
  if t.startswith('## '):finish();section=t[3:];add(section,'heading',section);continue
  if t.startswith('### '):finish();add(t[4:],'heading',section);continue
  if re.match(r'^[٠-٩]+ ',t):group.append(add(t,'step',section));continue
  finish()
  if section=='التمهيد':numpre+=1;add(t,'prose',section,7700+numpre)
  elif section=='ملحق الاعتراضات':add(t,'objection',section)
  else:
   ft=7703 if t.startswith('ص١ ') else 7704 if t.startswith('ص٢ ') else 7705 if t.startswith('ص٣ ') else 7706 if t.startswith('م١ ') and section=='مواد تقرير الحجة' else 7707 if t.startswith('م٢ ') and section=='مواد تقرير الحجة' else 7708 if t.startswith('م٣ ') and section=='مواد تقرير الحجة' else None
   add(t,'step',section,ft)
 finish();print('groups',[len(g) for g in groups]);assert len(groups)==10
 plans=[[(1,4)],[(2,4)],[(2,5)],[],[(3,9)],[(4,7),(7,12),(10,11),(11,12),(13,18)],[(5,9),(9,12),(18,19),(19,24),(20,23)],[(6,8),(8,14),(9,13)],[(4,9)],[(4,9),(10,11),(11,12)]]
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
   t=cf.make_grid(local,rg,depth,starts,8640);t.find(W+'tblPr/'+W+'tblCaption').set(W+'val','EthicsFitch')
  for k,x in scope.items():
   q=next(r for r in local.iter(W+'p') if r.get(P)==k);tr=q.getparent().getparent() if q.getparent().tag==W+'tc' else None
   if x['depth']:
    assert tr is not None;c=tr.findall(W+'tc');assert len(c)==x['depth']+1;assert all(v.find(W+'tcPr/'+W+'tcBorders/'+W+'right').get(W+'val')=='single' for v in c[:-1]);assert (c[-1].find(W+'tcPr/'+W+'tcBorders/'+W+'bottom').get(W+'val')=='single')==x['opening']
   else:assert tr is None
  geometry.append({'intervals':plan,'rows':scope})
 assert [(q.get(P),cf.txt(q)) for q in local.iter(W+'p') if q.get(P)]==[(x['pid'],x['text']) for x in rows]
 fragment=b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in local);fpart=b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in nn);base=get(raw,'7D4E0067');pos=raw.index(base)+len(base);nxt=get(raw,'18BD28BE');assert raw[pos:].lstrip().startswith(nxt);fpos=fraw.rindex(b'</w:footnotes>');newraw=raw[:pos]+fragment+raw[pos:];newf=fraw[:fpos]+fpart+fraw[fpos:];assert newraw[:pos]+newraw[pos+len(fragment):]==raw and newf[:fpos]+newf[fpos+len(fpart):]==fraw;E.fromstring(newraw);E.fromstring(newf)
 with ZipFile(dst,'w') as out:
  for item in z.infolist():out.writestr(deepcopy(item),newraw if item.filename=='word/document.xml' else newf if item.filename=='word/footnotes.xml' else z.read(item.filename))
 with ZipFile(dst) as out:assert all(out.read(k)==z.read(k) for k in z.namelist() if k not in ('word/document.xml','word/footnotes.xml'))
 audit={'state':'native isolated candidate; all source and scope exact; models and visual pending; source excerpts AA checked; no all-Kant refutation assertion','source_sha':H(src.read_bytes()),'candidate_sha':H(dst.read_bytes()),'after':'7D4E0067','next':'18BD28BE','old_document_sha':H(raw),'new_document_sha':H(newraw),'old_footnotes_sha':H(fraw),'new_footnotes_sha':H(newf),'inverse_exact':True,'other_zip_parts_exact':True,'rows':rows,'geometry':geometry,'new_notes':notes,'source_anchors':anchors,'primary_urls':['https://korpora.org/kant/aa04/421.html','https://korpora.org/kant/aa04/424.html','https://korpora.org/kant/aa04/429.html','https://korpora.org/kant/aa04/440.html','https://korpora.org/kant/aa04/447.html','https://korpora.org/kant/aa04/448.html','https://korpora.org/kant/aa04/450.html','https://korpora.org/kant/aa04/453.html','https://korpora.org/kant/aa04/454.html','https://korpora.org/kant/aa05/029.html','https://korpora.org/kant/aa05/031.html','https://korpora.org/kant/aa05/047.html'],'fragment_gzip_b64':base64.b64encode(gzip.compress(fragment,mtime=0)).decode(),'footnotes_gzip_b64':base64.b64encode(gzip.compress(fpart,mtime=0)).decode()}
 (p/'kant-native-report-v4.json').write_text(json.dumps(audit,ensure_ascii=False,indent=2));print({'candidate_sha':audit['candidate_sha'],'paragraphs':len(rows),'groups':len(groups),'proof_steps':sum(len(g) for g in groups),'rails':sum(x['depth']>0 for g in geometry for x in g['rows'].values()),'openings':sum(x['opening'] for g in geometry for x in g['rows'].values()),'notes':len(notes)})
