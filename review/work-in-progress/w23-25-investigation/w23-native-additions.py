from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from xml.sax.saxutils import escape
from copy import copy
import re,json,hashlib,html
D=Path('w23-25-recovery');src=D/'w23-native-existing-pilot.docx';out=D/'w23-native-additions-pilot.docx';W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';DOC='word/document.xml';FN='word/footnotes.xml';sh=lambda b:hashlib.sha256(b).hexdigest();P=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)';j=json.load(open(D/'w23-new-objections.json'));note=' المراد بالوجود الرتبي في الوصل ١٤، ت١٤، الثبوت التقويمي من حيث خروجه عن العدم المحض في رتبة الحكم. ويختص القبول بجهة متميزة من أصل الفعلية بحسب الوصل ١٠، البرهان الأول، الخطوة ٢٧.'
def locate(x,k):
 hits=list(re.finditer(rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',x,re.S));assert len(hits)==1,k;return hits[0]
def slots(x):return [html.unescape((a[2] or b'').decode()) for a in re.finditer(P,x,re.S)]
def rewrite(x,vals):
 i=iter(vals)
 def f(a):
  s=next(i);old=html.unescape((a[2] or b'').decode());
  if s==old:return a.group()
  if a[4]:assert not s;return a.group()
  return a[1]+escape(s).encode()+a[3]
 y=re.sub(P,f,x,flags=re.S);assert slots(y)==vals;return y
with ZipFile(src) as z:
 x=z.read(DOC);fx=z.read(FN);r=E.fromstring(x);fr=E.fromstring(fx);ids={p.get(A) for p in r.iter(W+'p') if p.get(A)}|{p.get(A) for p in fr.iter(W+'p') if p.get(A)};assert not ids.intersection(e['id'] for e in j['entries']);b=r.find(W+'body');a=next(p for p in b if p.get(A)==j['anchor_after']);c=next(p for p in b if p.get(A)==j['anchor_before']);assert b.index(c)==b.index(a)+1
 template_map={};added=[]
 for e in j['entries']:
  k=e['template'];template=locate(x,k).group();p=next(p for p in r.iter(W+'p') if p.get(A)==k);assert p.getparent() is b and not list(p.iter(W+'footnoteReference'));ss=slots(template);non=[i for i,v in enumerate(ss) if v];assert non;ns=[e['draft2'] if i==non[0] else '' if i in non else a for i,a in enumerate(ss)];raw=rewrite(template,ns);raw=raw.replace(b'w14:paraId="'+k.encode()+b'"',b'w14:paraId="'+e['id'].encode()+b'"',1);raw=re.sub(rb'w14:textId="[0-9A-F]+"',b'w14:textId="'+e['id'].encode()+b'"',raw,count=1);added.append(raw)
 loc=locate(x,j['anchor_before']);payload=b''.join(added);y=x[:loc.start()]+payload+x[loc.start():];assert y[:loc.start()]+y[loc.start()+len(payload):]==x
 fn=locate(fx,'7A2300A2');old=fn.group();ss=slots(old);assert ss[0]==' ' and len(ss)==2;nv=[' ',note[1:]];new=rewrite(old,nv);fy=fx[:fn.start()]+new+fx[fn.end():];assert fy[:fn.start()]+old+fy[fn.start()+len(new):]==fx
 rr=E.fromstring(y);rf=E.fromstring(fy);p=next(p for p in rr.iter(W+'p') if p.get(A)=='1BDAB1FB');assert [n.get(W+'id') for n in p.iter(W+'footnoteReference')]==['174'];n=next(p for p in rf.iter(W+'p') if p.get(A)=='7A2300A2');assert ''.join(t.text or '' for t in n.iter(W+'t'))==note
 for e in j['entries']:
  p=next(p for p in rr.iter(W+'p') if p.get(A)==e['id']);assert ''.join(t.text or '' for t in p.iter(W+'t'))==e['draft2']
 with ZipFile(out,'w') as o:
  o.comment=z.comment
  for i in z.infolist():o.writestr(copy(i),y if i.filename==DOC else fy if i.filename==FN else z.read(i.filename))
 with ZipFile(out) as o:assert o.testzip() is None and all(z.read(k)==o.read(k) for k in z.namelist() if k not in {DOC,FN})
 report={'base_sha256':sh(src.read_bytes()),'candidate_sha256':sh(out.read_bytes()),'new_body_ids':[e['id'] for e in j['entries']],'footnote_id':'174','footnote_anchor':'7A2300A2','old_note':''.join(ss),'new_note':note,'note_sha256':sh(note.encode()),'old_note_sha256':sh(''.join(ss).encode()),'exact_inverse_document_xml':True,'exact_inverse_footnotes_xml':True,'other_zip_parts_byte_exact':True,'anchor_after':j['anchor_after'],'anchor_before':j['anchor_before']};(D/'w23-native-additions-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=1));print(report)
