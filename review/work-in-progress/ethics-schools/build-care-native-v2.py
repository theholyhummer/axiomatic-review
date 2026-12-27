from pathlib import Path
from lxml import etree as E
from zipfile import ZipFile
from copy import deepcopy
import json,re,hashlib,gzip,base64
import continuous_fitch as cf
p=Path('ethics-schools-work');src=p/'ethics-scanlon-native.docx';dst=p/'ethics-care-native.docx';W=cf.W;P=cf.P;H=lambda b:hashlib.sha256(b).hexdigest();text=(p/'care-ethics-v4.md').read_text();oldreport=json.loads((p/'scanlon-native-report.json').read_text());assert H(src.read_bytes())==oldreport['candidate_sha']
def get(raw,k):
 a=list(re.finditer(rb'<w:p(?=[ >])[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S));assert len(a)==1,(k,len(a));return a[0].group()
with ZipFile(src) as z:
 raw=z.read('word/document.xml');fraw=z.read('word/footnotes.xml');root=E.fromstring(raw);body=root.find(W+'body');idx={q.get(P):q for q in root.iter(W+'p') if q.get(P)};froot=E.fromstring(fraw)
 assert body.index(idx['18BD28BE'])==body.index(idx['7D5300DA'])+1
 anchors={k:v for k,v in json.loads((p/'ethics-zero-mill-v5.json').read_text())['anchor_text_lock'].items() if k in ('W47/1','W47/3','W47/t1','W50/8','W52/6')}
 for k,v in anchors.items():assert cf.txt(idx[v['pid']])==v['text'],k
 templates={'title':idx['09608797'],'heading':idx['5053743E'],'prose':idx['1B231876'],'step':idx['3770E2A9'],'objection':idx['1EAB988B']}
 mark=next(x.getparent() for x in root.iter(W+'footnoteReference'));oldnote=next(x for x in reversed(froot) if int(x.get(W+'id'))>0)
 notes={8201:'كارول جليغان، In a Different Voice: Women’s Conceptions of Self and of Morality، Harvard Educational Review، ٤٧(٤)، ١٩٧٧، ص٤٨١ وما بعده؛ وفي ص٥١١ وصف الحكم من جهة المسؤولية. وانظر بحثها The Contribution of Women’s Thought to Developmental Theory: The Elimination of Sex Bias in Moral Development Research and Education، ١٩٨٢، ERIC ED226301، في وصف العينات المشتركة من الجنسين ووجهي الحكم من العدل والرعاية. جهة الإحالة بيان منشأ المسألة النفسي، وليست مادة إثبات الحكم على الفعل.',8202:'نيل نودينغز، An Ethic of Caring and Its Implications for Instructional Arrangements، American Journal of Education 96(2)، ١٩٨٨، ص٢١٩؛ في الرعاية الطبيعية والتوجه إلى المرعي واستجابته. وفرجينيا هلد، The Ethics of Care: Personal, Political, and Global، أكسفورد ٢٠٠٦، الفصل الأول ص١٠ وص١١، الفصل الثاني ص٣٧ وص٣٨ وص٤١، الفصل الرابع ص٧١ وص٧٢ وص٧٤.',8203:'نودينغز، An Ethic of Caring and Its Implications for Instructional Arrangements، ١٩٨٨، ص٢١٩؛ في الرعاية الطبيعية مبدأ وغاية، وعمل الإحساس بالواجب في إعادتها. وانظر Caring، طبعة ٢٠١٣، الفصل الخامس، مطلع الفصل ص١٠٤ (مقتطف الناشر) في التعاطف والتطلع إلى استبقاء لحظات الرعاية.',8204:'نودينغز، المقالة المذكورة، ص٢١٩، في تمايز مساهمة الراعي من جهة التلقي وتحول الدافع، ومساهمة المرعي من جهة الاستجابة. وانظر Caring، طبعة ٢٠١٣، الفصل الثاني، مستهل الفصل ص٣٠ (مقتطف الناشر) في التلقي دون إسقاط ما في نفس الراعي على المرعي.',8205:'فرجينيا هلد، The Ethics of Care، الفصل الثاني ص٣٧ وص٣٨ وص٣٩، في الممارسة والقيمة، واعتبار الدوافع والعلاقة، ورفض رد الحكم الخلقي إلى وصف ما وقع في التاريخ.',8206:'هلد، الكتاب نفسه، الفصل الرابع ص٧١ وص٧٢ وص٧٤، في تقدم الرعاية السببي من جهة قيام الحياة، وفي إطارها الأوسع من جهة القيمة مع حفظ تميز العدل والمنفعة والفضيلة.',8207:'هلد، الكتاب نفسه، الفصل الثاني ص٤١، في تقدم الرعاية في ممارسات معينة كالعمل في رعاية الأطفال، وتقدم العدل في أنواع من العمل السياسي، مع اعتبار القيمة الأخرى في محلها.',8208:'هلد، الكتاب نفسه، الفصل الأول ص١٠ وص١١، في عمل بعض العواطف في تبين جهات الحال الخلقي، وإمكان فسادها ومجاوزة مقتضى الرعاية إلى التسلط، والحاجة إلى الحكم عليها بحسب القيمة.'}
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
  counter+=1;k=f'7D54{counter:04X}';assert k not in idx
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
  if re.match(r'^[٠-٩]+ ',t):
   ft=8208 if section.startswith('المطلب الرابع') and t.startswith('١ ') else None
   group.append(add(t,'step',section,ft));continue
  finish()
  if section in ('التمهيد','تمهيد'):numpre+=1;add(t,'prose',section,8200+numpre)
  elif section=='ملحق الاعتراضات':add(t,'objection',section)
  else:
   ft=8203 if t.startswith('ص١ ') else 8204 if t.startswith('ص٢ ') else 8205 if t.startswith('ص٣ ') else 8206 if t.startswith('ص٤ ') else 8207 if t.startswith('ص٥ ') else None
   add(t,'step',section,ft)
 finish();print('groups',[len(g) for g in groups]);assert [len(g) for g in groups]==[5,6,5,12,14,6,6,6,6,12,11,12,12,15]
 plans=[[(3,5)],[(3,6)],[],[(3,4),(4,11),(5,10)],[(4,5),(5,13),(7,12)],[(3,6)],[(3,6)],[(3,6)],[],[(3,10)],[(4,9)],[(3,9)],[(4,10)],[(7,12)]]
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
 fragment=b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in local);fpart=b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in nn);base=get(raw,'7D5300DA');pos=raw.index(base)+len(base);nxt=get(raw,'18BD28BE');assert raw[pos:].lstrip().startswith(nxt);fpos=fraw.rindex(b'</w:footnotes>');newraw=raw[:pos]+fragment+raw[pos:];newf=fraw[:fpos]+fpart+fraw[fpos:];assert newraw[:pos]+newraw[pos+len(fragment):]==raw and newf[:fpos]+newf[fpos+len(fpart):]==fraw;E.fromstring(newraw);E.fromstring(newf)
 with ZipFile(dst,'w') as out:
  for item in z.infolist():out.writestr(deepcopy(item),newraw if item.filename=='word/document.xml' else newf if item.filename=='word/footnotes.xml' else z.read(item.filename))
 with ZipFile(dst) as out:assert all(out.read(k)==z.read(k) for k in z.namelist() if k not in ('word/document.xml','word/footnotes.xml'))
 audit={'state':'native isolated care ethics critique; exact primary Gilligan, Noddings, Held passages; exact book anchors; models and visual pending; no blanket refutation','source_sha':H(src.read_bytes()),'candidate_sha':H(dst.read_bytes()),'after':'7D5300DA','next':'18BD28BE','old_document_sha':H(raw),'new_document_sha':H(newraw),'old_footnotes_sha':H(fraw),'new_footnotes_sha':H(newf),'inverse_exact':True,'other_zip_parts_exact':True,'rows':rows,'geometry':geometry,'new_notes':notes,'source_anchors':anchors,'primary_urls':['https://www.researchgate.net/profile/Carol-Gilligan/publication/253543593_In_a_Different_Voice_Women%27s_Conceptions_of_Self_and_of_Morality/links/540874320cf23d9765b2aa79/In-a-Different-Voice-Womens-Conceptions-of-Self-and-of-Morality.pdf','https://files.eric.ed.gov/fulltext/ED226301.pdf','https://brockinstitute.org/wp-content/uploads/2017/08/Noddings.pdf','https://uwethicsofcare.gws.wisc.edu/wp-content/uploads/2020/03/Held-The-Ethics-of-Care-Personal-Political-and-Global-by-Virginia-Held.pdf'],'fragment_gzip_b64':base64.b64encode(gzip.compress(fragment,mtime=0)).decode(),'footnotes_gzip_b64':base64.b64encode(gzip.compress(fpart,mtime=0)).decode()}
 (p/'care-native-report.json').write_text(json.dumps(audit,ensure_ascii=False,indent=2));print({'candidate_sha':audit['candidate_sha'],'paragraphs':len(rows),'groups':len(groups),'proof_steps':sum(len(g) for g in groups),'rails':sum(x['depth']>0 for g in geometry for x in g['rows'].values()),'openings':sum(x['opening'] for g in geometry for x in g['rows'].values()),'notes':len(notes)})
