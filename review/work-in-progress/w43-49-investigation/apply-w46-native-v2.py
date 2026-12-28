from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json,copy,re,html,hashlib
from xml.sax.saxutils import escape
D=Path(__file__).parent;src=Path('restored-root/broad-7a283dd2.docx');out=D/'w46-native-existing-candidate.docx';W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';sha=lambda x:hashlib.sha256(x).hexdigest()
assert sha(src.read_bytes())=='7a283dd2a3182342c1f9ded30f97a9d14ca5ce112cd966045d17e5f2d2df4018'
rows={q['id']:q for j in range(1,6) for q in json.load(open(D/('w46-batch04-v2.json' if j==4 else f'w46-batch{j:02}.json')))['rows']};assert len(rows)==169
PAT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
with ZipFile(src) as z:
 raw=z.read('word/document.xml');doc=E.fromstring(raw);ps={p.get(A):p for p in doc.iter(W+'p')if p.get(A)in rows};assert len(ps)==len(rows)
 substitutions={};holds=[];notes={};geometry={}
 for k,q in rows.items():
  p=ps[k];ts=list(p.iter(W+'t'));s=[t.text or ''for t in ts];assert ''.join(s)==q['before'];assert sha(q['before'].encode())==q['before_sha256'];assert sha(q['after'].encode())==q['after_sha256']
  ns=['' for t in ts];refs=list(p.iter(W+'footnoteReference'));notes[k]=[x.get(W+'id')for x in refs]
  if refs:
   assert 'note_slots' in q
   vals=list(q['note_slots'])
   if len(vals)==len(refs):vals.append('')
   assert len(vals)==len(refs)+1,(k,len(refs),vals)
   ix=0;groups=[[]]
   for n in p.iter():
    if n.tag==W+'t':groups[-1].append(ix);ix+=1
    if n.tag==W+'footnoteReference':groups.append([])
   assert len(groups)==len(vals)
   for group,val in zip(groups,vals):
    if not group:assert not val;continue
    first=next(i for i in group if s[i]);ns[first]=val
  else:
   assert 'note_slots' not in q
   non=[i for i,x in enumerate(s)if x];styles=[]
   for i in non:
    rp=ts[i].getparent().find(W+'rPr');rp=copy.deepcopy(rp) if rp is not None else None
    if rp is not None:
     for a in rp.iter(W+'rFonts'):a.attrib.pop(W+'hint',None)
    styles.append(E.tostring(rp)if rp is not None else b'')
   if k=='75B43241':assert s[:2]==['م1',' '];ns=[q['after'][:2],' ',q['after'][3:]]
   elif len(set(styles))==1:ns[non[0]]=q['after']
   else:
    holds.append({'id':k,'reason':'distinct run styles','slots':s,'styles':[v.decode()for v in set(styles)]});continue
  assert ''.join(ns)==q['after'],(k,ns,q['after'])
  substitutions[k]=(s,ns)
  tr=next((n for n in p.iterancestors()if n.tag==W+'tr'),None)
  if tr is not None:geometry[k]={'row_props':sha(E.tostring(tr.find(W+'trPr')))if tr.find(W+'trPr')is not None else None,'cells':len(tr.findall(W+'tc'))}
 P=re.compile(rb'<w:p\b[^>]*w14:paraId="('+b'|'.join(k.encode()for k in substitutions)+rb')"[^>]*>.*?</w:p>',re.S);edits={}
 def apply(m):
  rawp=m.group();k=m[1].decode();s,ns=substitutions[k];actual=[html.unescape((a[2]or b'').decode())for a in re.finditer(PAT,rawp,re.S)];assert actual==s,(k,actual,s);it=iter(ns)
  def sub(a):
   v=next(it);old=html.unescape((a[2]or b'').decode())
   if old==v:return a.group()
   if a[4]:assert not v;return a.group()
   return a[1]+escape(v).encode()+a[3]
  new=re.sub(PAT,sub,rawp,flags=re.S);edits[k]=(rawp,new);return new
 new=P.sub(apply,raw);assert len(edits)==len(substitutions);assert P.sub(lambda m:edits[m[1].decode()][0],new)==raw
 newroot=E.fromstring(new);newps={p.get(A):p for p in newroot.iter(W+'p')if p.get(A)in substitutions};
 for k,p in newps.items():assert ''.join(t.text or ''for t in p.iter(W+'t'))==rows[k]['after'];assert [x.get(W+'id')for x in p.iter(W+'footnoteReference')]==notes[k]
 with ZipFile(out,'w')as o:
  o.comment=z.comment
  for a in z.infolist():o.writestr(copy.copy(a),new if a.filename=='word/document.xml' else z.read(a.filename))
 with ZipFile(out)as o:assert o.testzip()is None and all(o.read(n)==z.read(n)for n in z.namelist()if n!='word/document.xml')
 report={'base_sha256':sha(src.read_bytes()),'candidate_sha256':sha(out.read_bytes()),'count':len(edits),'native_style_holds':holds,'notes_preserved':{k:v for k,v in notes.items()if v},'exact_raw_inverse':True,'other_zip_parts_exact':True,'geometry':geometry,'changed_ids':list(edits)}
 (D/'w46-native-existing-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=1));print(len(edits),len(holds),len(geometry),report['candidate_sha256']);print([(k,v)for k,v in notes.items()if v]);print([h['id']for h in holds])
