from pathlib import Path
from lxml import etree as E
from zipfile import ZipFile
from copy import deepcopy
import json,re,hashlib,gzip,base64
import continuous_fitch as cf
p=Path('ethics-schools-work');src=p/'ethics-gauthier-native.docx';dst=p/'ethics-scanlon-native.docx';W=cf.W;P=cf.P;H=lambda b:hashlib.sha256(b).hexdigest();text=(p/'scanlon-contract-v5.md').read_text();oldreport=json.loads((p/'gauthier-native-report.json').read_text());assert H(src.read_bytes())==oldreport['candidate_sha']
def get(raw,k):
 a=list(re.finditer(rb'<w:p(?=[ >])[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S));assert len(a)==1,(k,len(a));return a[0].group()
with ZipFile(src) as z:
 raw=z.read('word/document.xml');fraw=z.read('word/footnotes.xml');root=E.fromstring(raw);body=root.find(W+'body');idx={q.get(P):q for q in root.iter(W+'p') if q.get(P)};froot=E.fromstring(fraw)
 assert body.index(idx['18BD28BE'])==body.index(idx['7D5200B3'])+1
 anchors={k:v for k,v in json.loads((p/'ethics-zero-mill-v5.json').read_text())['anchor_text_lock'].items() if k in ('W47/1','W47/3','W47/t1','W47/t3','W52/6')}
 for k,v in anchors.items():assert cf.txt(idx[v['pid']])==v['text'],k
 templates={'title':idx['09608797'],'heading':idx['5053743E'],'prose':idx['1B231876'],'step':idx['3770E2A9'],'objection':idx['1EAB988B']}
 mark=next(x.getparent() for x in root.iter(W+'footnoteReference'));oldnote=next(x for x in reversed(froot) if int(x.get(W+'id'))>0)
 notes={8101:'ت. م. سكانلون، What We Owe to Each Other، هارفرد، ١٩٩٨، الفصل الخامس §٢ ص١٩٢ وص١٩٤ في فرق معقولية الرد وعقلانية تحصيل الاتفاق، وص١٩٥ في تعيين الفعل الذي لا يمكن تعليله بقاعدة لا يصح ردها. وانظر مقالته Contractualism and Utilitarianism، ١٩٨٢، ص١١٦ من النص المعاد طبعه، في الفرق بين قبول الحجة بالفعل وصحة التبرير.',8102:'سكانلون، الكتاب نفسه، الفصل الخامس §٣ ص١٩٩ في المبدأ بوصفه حكما في أنواع أسباب الفعل؛ §٦ ص٢١٤ في تعاضد المبادئ، وص٢١٥ في الفرق بين ما يعتبر سببا للاعتراض وما تكون له قوة في الرد.',8103:'سكانلون، Wrongness and Reasons: A Re-examination، Oxford Studies in Metaethics، المجلد الثاني، ٢٠٠٧، ص١٠ وص١٢. وانظر حديثه المنشور بعنوان The Path to What We Owe to Each Other، Politika، ٢١ أكتوبر ٢٠٢٠، قسم Contractualism and the idea of justifiability to others، في التبرير العام والمقياس التعاقدي المخصوص.',8104:'سكانلون، What We Owe to Each Other، V، ص١٩١ في قصد العثور على مبادئ لا يصح للآخرين ردها مع مشاركتهم في القصد، وص١٩٥ في تعيين خطأ الفعل بحسب ما يصدق على القواعد المبيحة له.',8105:'سكانلون، الكتاب نفسه، V، §٢ ص١٩٢ وص١٩٤، في معقولية الرد من جهة المعلومات والأسباب المتعلقة بالمطالب، وتمايزها عن استراتيجية تحصيل الاتفاق.',8106:'سكانلون، الكتاب نفسه، V، §٦ ص٢١٤ وص٢١٥، في حكم الاستحقاقات الأخرى المتعاضدة في البحث، وفرق الحكم بأن الاعتبار سبب عن الحكم بثبوت قوته في الرد المعقول؛ وص٢١٧ في اشتمال الحكم على أسباب الرد على مادة معيارية.',8107:'سكانلون، What We Owe to Each Other، V، ص١٩٩: المبدأ حكم عام على أصناف أسباب الفعل، وقد يتفاوت وجه تطبيقه من جهة ما يصح منها في المورد المخصوص.',8108:'سكانلون، Wrongness and Reasons: A Re-examination، ٢٠٠٧، ص٧ وص٨ وص١٠، في عمل الأحكام الخلقية في تعيين ما يصدق عليه وصف السبب ذي القوة في حال الفاعل، وفي الرتبتين الأولية والعليا للسؤال عن الأسباب.',8109:'سكانلون، The Path to What We Owe to Each Other، حديث أجراه لوك فوانو بالتعاون مع فيرونيك مونيوث دارديه في ٢٠١٧، وفرغه فيكتور ماردلا وأضاف سؤالا عن التعاقد؛ منشور ٢١ أكتوبر ٢٠٢٠، قسم Contractualism and the idea of justifiability to others. https://www.politika.io/en/article/the-path-to-what-we-owe-to-each-other .',8110:'سكانلون، الحديث نفسه المنشور ٢٠٢٠، قسم Contractualism and the idea of justifiability to others، في الأسباب الشخصية وأثر تعدد أصحاب المطالب وفرق جمع مقادير المنافع والآلام من الحكم بقوة أسباب الاعتراض.'}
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
  counter+=1;k=f'7D53{counter:04X}';assert k not in idx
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
   ft=8108 if section.startswith('المطلب السابع') and t.startswith('١ ') else 8109 if section.startswith('المطلب الثامن') and t.startswith('١ ') else 8110 if section.startswith('المطلب التاسع') and t.startswith('١ ') else None
   group.append(add(t,'step',section,ft));continue
  finish()
  if section in ('التمهيد','تمهيد'):numpre+=1;add(t,'prose',section,8100+numpre)
  elif section=='ملحق الاعتراضات':add(t,'objection',section)
  else:
   ft=8104 if t.startswith('ص١ ') else 8105 if t.startswith('ص٢ ') else 8106 if t.startswith('ص٣ ') else 8107 if t.startswith('ت٦* ') else None
   add(t,'step',section,ft)
 finish();print('groups',[len(g) for g in groups]);assert [len(g) for g in groups]==[6,6,6,6,12,12,15,12,14,12,16,11,15,16]
 plans=[[(3,6)],[(3,6)],[(3,6)],[],[(3,6),(6,8),(8,11)],[(6,10)],[(3,8),(10,11),(11,14)],[(3,9)],[(5,7),(7,14),(9,13)],[(4,9)],[(4,9),(11,16)],[(4,8)],[(5,7),(7,8),(10,13)],[(8,13)]]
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
 fragment=b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in local);fpart=b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in nn);base=get(raw,'7D5200B3');pos=raw.index(base)+len(base);nxt=get(raw,'18BD28BE');assert raw[pos:].lstrip().startswith(nxt);fpos=fraw.rindex(b'</w:footnotes>');newraw=raw[:pos]+fragment+raw[pos:];newf=fraw[:fpos]+fpart+fraw[fpos:];assert newraw[:pos]+newraw[pos+len(fragment):]==raw and newf[:fpos]+newf[fpos+len(fpart):]==fraw;E.fromstring(newraw);E.fromstring(newf)
 with ZipFile(dst,'w') as out:
  for item in z.infolist():out.writestr(deepcopy(item),newraw if item.filename=='word/document.xml' else newf if item.filename=='word/footnotes.xml' else z.read(item.filename))
 with ZipFile(dst) as out:assert all(out.read(k)==z.read(k) for k in z.namelist() if k not in ('word/document.xml','word/footnotes.xml'))
 audit={'state':'native isolated Scanlon critique; exact primary 1982, 1998, 2007 and 2020 passages; exact book anchors; models and visual pending; no blanket refutation','source_sha':H(src.read_bytes()),'candidate_sha':H(dst.read_bytes()),'after':'7D5200B3','next':'18BD28BE','old_document_sha':H(raw),'new_document_sha':H(newraw),'old_footnotes_sha':H(fraw),'new_footnotes_sha':H(newf),'inverse_exact':True,'other_zip_parts_exact':True,'rows':rows,'geometry':geometry,'new_notes':notes,'source_anchors':anchors,'primary_urls':['https://sites.pitt.edu/~mthompso/readings/scanlon_contractualism.pdf','https://e-edu.nbu.bg/pluginfile.php/314831/mod_resource/content/0/scanlon_5.1-3.pdf','https://e-edu.nbu.bg/pluginfile.php/314832/mod_resource/content/0/scanlon_6.pdf','https://api.pageplace.de/preview/DT0400.9780191527272_A24387177/preview-9780191527272_A24387177.pdf','https://www.politika.io/en/article/the-path-to-what-we-owe-to-each-other'],'fragment_gzip_b64':base64.b64encode(gzip.compress(fragment,mtime=0)).decode(),'footnotes_gzip_b64':base64.b64encode(gzip.compress(fpart,mtime=0)).decode()}
 (p/'scanlon-native-report.json').write_text(json.dumps(audit,ensure_ascii=False,indent=2));print({'candidate_sha':audit['candidate_sha'],'paragraphs':len(rows),'groups':len(groups),'proof_steps':sum(len(g) for g in groups),'rails':sum(x['depth']>0 for g in geometry for x in g['rows'].values()),'openings':sum(x['opening'] for g in geometry for x in g['rows'].values()),'notes':len(notes)})
