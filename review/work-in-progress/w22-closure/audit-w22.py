from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json,re,hashlib,glob
D=Path('w22-recovery');W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'; sh=lambda s:hashlib.sha256(s.encode()).hexdigest();text=lambda p:''.join(t.text or '' for t in p.iter(W+'t'))
rows={};holds=[]
for f in sorted((D/'final-patch-ledger').glob('w22-batch*.json')) or sorted(D.glob('w22-batch*.json')):
 j=json.load(open(f));rows.update({r['id']:r for r in j['rows']});holds+=j.get('holds',[])
files=[Path('recovery/r2.docx'),Path('recovery/r2-reviewed.docx'),Path('broad-recovery/broad-7a283dd2.docx'),D/'w22-native-fitch-candidate.docx'];docs=[];pss=[]
for f in files:
 with ZipFile(f) as z:r=E.fromstring(z.read('word/document.xml'))
 pp=[p for p in r.iter(W+'p') if p.get(A)];a=next(i for i,p in enumerate(pp) if p.get(A)=='6F59C7AC');b=next(i for i,p in enumerate(pp) if p.get(A)=='629B699D');pps={p.get(A):p for p in pp[a:b] if text(p).strip()};pss.append(pps);docs.append({k:text(p) for k,p in pps.items()})
assert list(map(len,docs))==[585,588,588,588]; assert set(docs[0])<=set(docs[1])==set(docs[2])==set(docs[3]);assert len(rows)==495 and len(holds)==9
lex=[r'ليس[^.؛\n]{0,120}\bبل\b',r'لا [^.؛\n]{0,120}\bإنما\b',r'فحسب',r'دليل (?:مستقل|زائد)',r'[٠-٩0-9]+\s*[–—-]\s*[٠-٩0-9]+',r'يحتاج إلى',r'يطلب (?:دليلا|برهانا|إثبات)'];coverage=[]; model=[]; hypotheses=[]; openings=[]; flags=[]; table=[]
for k in docs[3]:
 t=docs[3][k];p=pss[3][k];r=rows.get(k);status='candidate local native' if r else 'scientific hold, unchanged broad not approved' if k in holds else 'protected heading or claim';expected=r['new'] if r else docs[2][k];assert t==expected
 if r:
  assert r['old']==docs[2][k];assert r['old_sha256']==sh(docs[2][k]);assert r['new_sha256']==sh(t);assert r['source_sha256']==(sh(docs[0][k]) if k in docs[0] else None);assert r['reviewed_sha256']==sh(docs[1][k]);model.append({'anchor':k,'version':'original_broad','text':docs[2][k]})
 model.append({'anchor':k,'version':'actual_candidate','text':t});coverage.append({'id':k,'status':status,'source_sha256':sh(docs[0][k]) if k in docs[0] else None,'reviewed_sha256':sh(docs[1][k]),'broad_sha256':sh(docs[2][k]),'actual_sha256':sh(t)})
 if any(re.search(q,t) for q in lex):flags.append({'id':k,'status':status,'text':t,'patterns':[q for q in lex if re.search(q,t)]})
 hypmarker=bool(re.search(r'\(فرض (?:الخلف|الشق(?: الأول| المقابل للعينية)?|الاعتراض|الخارج عن الحصر|المغايرة)[،,\s)]',t));tr=next(p.iterancestors(W+'tr'),None)
 if tr is not None:
  cells=tr.findall(W+'tc');active=[]
  for c in cells:
   b=c.find(W+'tcPr/'+W+'tcBorders');active.append([] if b is None else [E.QName(x).localname for x in b if x.get(W+'val')=='single'])
  ti=next((i for i,c in enumerate(cells) if p in c.iter(W+'p')),None);opening=bool(ti is not None and 'bottom' in active[ti]);rails=sum('right' in b for b in active[:ti] if ti is not None);z={'id':k,'text':t,'active':active,'opening':opening,'rails':rails,'hypothesis_marker':hypmarker};table.append(z)
  if hypmarker and not opening:hypotheses.append(z)
  if opening and not hypmarker:openings.append(z)
 elif hypmarker:hypotheses.append({'id':k,'text':t,'outside_table':True})
report={'candidate_sha256':hashlib.sha256(files[-1].read_bytes()).hexdigest(),'source_counts':list(map(len,docs)),'coverage':coverage,'lexical_flags':flags,'table_rows':table,'hypothesis_flags':hypotheses,'opening_flags':openings,'hold_ids':holds}
for name,data in [('actual-audit.json',report),('model-input.json',model),('actual-text.json',docs[3])]: (D/name).write_text(json.dumps(data,ensure_ascii=False,indent=1))
print('candidate',report['candidate_sha256'],'versions',len(model),'table',len(table),'lexical',len(flags),'hypothesis',len(hypotheses),'opening',len(openings));
for l in [flags,hypotheses,openings]:
 for x in l:print(x['id'],x['text'][:130])
