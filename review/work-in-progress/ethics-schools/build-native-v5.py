from pathlib import Path
from lxml import etree as E
from zipfile import ZipFile
from copy import deepcopy
import json,re,hashlib,gzip,base64
import continuous_fitch as cf
p=Path('ethics-schools-work');src=Path('recovery/r2-reviewed.docx');dst=p/'ethics-zero-mill-native-v5.docx';d=json.loads((p/'ethics-zero-mill-v5.json').read_text());W=cf.W;P=cf.P; H=lambda b:hashlib.sha256(b).hexdigest(); m=d['mill']
assert H(src.read_bytes())==d['placement']['source_docx_sha']
def get(raw,k):
 a=list(re.finditer(rb'<w:p(?=[ >])[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S));assert len(a)==1,(k,len(a));return a[0].group()
def note_id(v):return v.get(W+'id')
with ZipFile(src) as z:
 raw=z.read('word/document.xml'); fraw=z.read('word/footnotes.xml'); root=E.fromstring(raw);b=root.find(W+'body'); idx={q.get(P):q for q in root.iter(W+'p') if q.get(P)};froot=E.fromstring(fraw)
 for k,v in d['anchor_text_lock'].items():assert cf.txt(idx[v['pid']])==v['text'],k
 assert cf.txt(idx[d['placement']['after']])==d['placement']['after_text']
 assert b.index(idx['18BD28BE'])==b.index(idx['1EAB988B'])+1
 # source format from actual chapter prose, title, proof and objection
 templates={'title':idx['09608797'],'heading':idx['5053743E'],'prose':idx['1B231876'],'step':idx['3770E2A9'],'objection':idx['1EAB988B']}
 # collect native footnote marker and template from original document
 mark=next(x.getparent() for x in root.iter(W+'footnoteReference')); oldnote=next(x for x in reversed(froot) if int(note_id(x))>0)
 footdata={7601:'جون ستيوارت ميل، النفعية، الطبعة السابعة، لندن: لونغمانز وغرين، 1879، الفصل الثاني، الفقرات المفتتحة بـ Human beings have faculties وI must again repeat؛ والفصل الرابع، Whatever may be the opinion؛ يذكر تفاوت اللذات ومناط المعيار وقيمة الفضيلة للفرد.',7602:'ميل، النفعية، الفصل الرابع، الفقرتان المفتتحتان بـ The only proof وNo reason can be given؛ والفصل الثالث، So far as to external sanctions؛ والفصل الثاني، But this is to mistake. تفصيل مساق الشهادة على الغايات وتمييز الجزاء والداعي عن المعيار.',7603:'ميل، النفعية، الفصل الثاني، فقرة I must again repeat وفقرة The only self-renunciation؛ مناط المعيار سعادة المعنيين، مع إمكان ترجيح التضحية بسعادة الفاعل.',7604:'ميل، النفعية، الفصل الرابع، فقرة The only proof، وفقرة No reason can be given؛ والفصل الأول، فقرة On the present occasion؛ شهادة الطلب وما يراه ممكنا من البرهان على الغايات النهائية.',7605:'ميل، النفعية، الفصل الثاني، فقرتا But this is to mistake وHe who saves؛ والفصل الثالث، الفقرتان So far as to external sanctions وThe ultimate sanction؛ فصل الداعي إلى الفعل والجزاء الباطن عن معيار صوابه.'}
 assert not set(footdata)&{int(note_id(x)) for x in froot}
 newnotes=[]
 for n,t in footdata.items():
  v=deepcopy(oldnote);v.set(W+'id',str(n));pp=v.find(W+'p');
  for node in list(v):
   if node is not pp:v.remove(node)
  for node in list(pp):
   if node.tag==W+'pPr':continue
   if node.find('.//'+W+'footnoteRef') is not None:continue
   pp.remove(node)
  cf.prop(pp.find(W+"pPr"),"keepLines",val=1);cf.order(pp.find(W+"pPr"),cf.PO)
  for k in list(pp.attrib):
   if 'paraId' in k or 'textId' in k:del pp.attrib[k]
  r=E.SubElement(pp,W+'r');rp=E.SubElement(r,W+'rPr');cf.sub(rp,'rFonts',ascii='Traditional Arabic',hAnsi='Traditional Arabic',cs='Traditional Arabic',eastAsia='Traditional Arabic');cf.sub(rp,'rtl',val=1);cf.sub(rp,'sz',val=24);cf.sub(rp,'szCs',val=24);tx=E.SubElement(r,W+'t');tx.set('{http://www.w3.org/XML/1998/namespace}space','preserve');tx.text=' '+t;newnotes.append(v)
 local=E.Element(W+'body',nsmap=root.nsmap); rows=[];counter=0
 def add(t,kind,section,foot=None,special=None):
  global counter
  if special:k=special
  else:counter+=1;k=f'7D4E{counter:04X}'
  assert k not in idx
  q=deepcopy(templates[kind]);q.set(P,k)
  for a in list(q.attrib):
   if 'textId' in a:q.attrib[a]='77777777'
  pr=q.find(W+'pPr');
  for child in list(q):
   if child is not pr:q.remove(child)
  tr=next(x for x in templates[kind].iter(W+'r') if x.find(W+'t') is not None);rr=deepcopy(tr);rp=rr.find(W+'rPr');
  for y in list(rr):
   if y is not rp:rr.remove(y)
  for y in list(rp):
   if y.tag==W+'rStyle':rp.remove(y)
  for n in ('b','bCs'):cf.prop(rp,n,val=1 if kind in ('title','heading') else 0)
  tx=E.SubElement(rr,W+'t');tx.text=t;q.append(rr)
  if kind=='heading':cf.prop(pr,'keepNext',val=1);cf.prop(pr,'keepLines',val=1)
  if kind=='title':cf.prop(pr,'keepNext',val=1)
  if kind=='prose' or kind=='objection':
   cf.prop(pr,'jc',val='both');cf.prop(pr,'bidi',val=1)
  if kind=='step':cf.text_format(q)
  if foot:
   mr=deepcopy(mark);mr.find('.//'+W+'footnoteReference').set(W+'id',str(foot));q.append(mr)
  cf.order(pr,cf.PO);local.append(q);rows.append({'pid':k,'section':section,'kind':kind,'text':t,'footnote':foot,'text_sha':H(t.encode())});return q
 for i,t in enumerate(d['zero']):add(t,'title' if i==0 else 'prose','zero')
 for i,t in enumerate(d['zero_routes']):add(t,'prose','zero',special=f'7D4E{0x100+i:04X}')
 add(m['title'],'title','mill')
 for i,t in enumerate(m['preamble']):add(t,'prose','mill-preamble',7601+i)
 headings={'المصادرات المذهبية','برهان المصادرة','التعريفات','برهان التعريف','البرهان','المقدمات','النقد من جهة مباني الكتاب','برهان المادة','مواد تقرير الحجة'}
 allgroups=[];group=[]; grpcount=0
 def finish():
  global group,grpcount
  if group:allgroups.append(group);group=[]
 for section in ('internal','external'):
  for t in m[section]:
   num=re.match(r'^([٠-٩]+) ',t)
   if num:
    q=add(t,'step',section);group.append(q)
   else:
    finish();kind='heading' if t in headings or t.startswith('المطلب') else 'step'; foot=7603 if t.startswith('ص١ ') else 7604 if t.startswith('م٢ ') and section=='internal' else 7605 if t.startswith('م٣ ') and section=='internal' else None;add(t,kind,section,foot,special='7D4E0101' if t=='مواد تقرير الحجة' else None)
  finish()
 add('ملحق الاعتراضات','heading','mill-objections')
 for t in m['objections']:add(t,'objection','mill-objections')
 # each group contains consecutive individually numbered paragraphs; endpoints exclusive
 plans=[[(1,4)],[],[(1,4)],[],[(4,7),(7,18),(8,10),(10,16),(12,15),(16,18)],[(4,11)],[(6,11)]]
 print('groups', [len(g) for g in allgroups]);assert len(allgroups)==len(plans)
 geom=[]
 for g,intervals in zip(allgroups,plans):
  depth={};starts=set(); run=[];groups=[]; nd={}
  for j,q in enumerate(g,1):
   k=q.get(P);nt=int(re.match(r'^([٠-٩]+) ',cf.txt(q))[1].translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')));assert nt==j
   a=[(x,y) for x,y in intervals if x<=j<y];nd[k]={'number':j,'depth':len(a),'scopes':a,'opening':any(x==j for x,y in a)}
   if a:
    depth[k]=len(a);run.append(q)
    if any(x==j for x,y in a):starts.add(k)
   elif run:groups.append(run);run=[]
  if run:groups.append(run)
  for g1 in groups:
   t=cf.make_grid(local,g1,depth,starts,8640);t.find(W+'tblPr/'+W+'tblCaption').set(W+'val','EthicsFitch')
  # verify exact visible rails and opening bottom
  for k,x in nd.items():
   q=next(y for y in local.iter(W+'p') if y.get(P)==k);tr=q.getparent().getparent() if q.getparent().tag==W+'tc' else None
   if x['depth']:
    assert tr is not None and len(tr.findall(W+'tc'))==x['depth']+1
    c=tr.findall(W+'tc'); assert all(v.find(W+'tcPr/'+W+'tcBorders/'+W+'right').get(W+'val')=='single' for v in c[:-1]);assert (c[-1].find(W+'tcPr/'+W+'tcBorders/'+W+'bottom').get(W+'val')=='single')==x['opening']
   else:assert tr is None
  geom.append({'intervals':intervals,'rows':nd})
 assert [(q.get(P),cf.txt(q)) for q in local.iter(W+'p') if q.get(P)]==[(r['pid'],r['text']) for r in rows]
 fragment=b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in local)
 after=get(raw,'1EAB988B');nextp=get(raw,'18BD28BE'); pos=raw.index(after)+len(after);assert raw[pos:].lstrip().startswith(nextp)
 newraw=raw[:pos]+fragment+raw[pos:]; ffragment=b''.join(E.tostring(q,encoding='UTF-8',with_tail=False) for q in newnotes);fpos=fraw.rindex(b'</w:footnotes>');newf=fraw[:fpos]+ffragment+fraw[fpos:]
 assert newraw[:pos]+newraw[pos+len(fragment):]==raw;assert newf[:fpos]+newf[fpos+len(ffragment):]==fraw
 E.fromstring(newraw);E.fromstring(newf)
 with ZipFile(dst,'w') as out:
  for item in z.infolist():out.writestr(deepcopy(item),newraw if item.filename=='word/document.xml' else newf if item.filename=='word/footnotes.xml' else z.read(item.filename))
 with ZipFile(dst) as out:assert all(out.read(k)==z.read(k) for k in z.namelist() if k not in ('word/document.xml','word/footnotes.xml'))
 audit={'state':'native isolated candidate, inverse exact, no model or visual clearance yet','source_sha':H(src.read_bytes()),'candidate_sha':H(dst.read_bytes()),'xml_old_sha':H(raw),'xml_new_sha':H(newraw),'footnotes_old_sha':H(fraw),'footnotes_new_sha':H(newf),'after':'1EAB988B','next':'18BD28BE','insertion_sha':H(fragment),'footnotes_insertion_sha':H(ffragment),'inverse_exact':True,'other_zip_parts_exact':True,'rows':rows,'geometry':geom,'new_notes':footdata,'insert_doc_gzip_b64':base64.b64encode(gzip.compress(fragment,mtime=0)).decode(),'insert_notes_gzip_b64':base64.b64encode(gzip.compress(ffragment,mtime=0)).decode()}
 (p/'native-report-v5.json').write_text(json.dumps(audit,ensure_ascii=False,indent=2));print({'candidate_sha':audit['candidate_sha'],'rows':len(rows),'groups':len(allgroups),'note_count':len(footdata),'rails':sum(x['depth']>0 for g in geom for x in g['rows'].values()),'openings':sum(x['opening'] for g in geom for x in g['rows'].values())})
