import re,zipfile,json,html,hashlib,copy,sys
from pathlib import Path
from xml.sax.saxutils import escape
D=Path('foucault-w17-19');base=Path('recovery/r2-reviewed.docx');out=D/'w18-native-batch01.docx';H=lambda b:hashlib.sha256(b).hexdigest()
assert H(base.read_bytes())=='38382a6246d335ae4376d88e7f5c1be74e4adc7dde369094be4bc91263f9c6d4'
rows=json.load(open(D/'w18-batch01-input.json'));models=json.load(open(D/'w18-batch01-models.json'));assert models['status']=='complete';assert models['text_versions']==24
reports={name:{(r['id'],r['side']):r for r in m['rows']} for name,m in models['models'].items()}
P=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)'
replacements=[];holds=[]
with zipfile.ZipFile(base) as z:
 x=z.read('word/document.xml');y=x
 for row in rows:
  k=row['id'];old,proposed=row['old'],row['proposed'];pattern=rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>'
  hits=list(re.finditer(pattern,y,re.S));assert len(hits)==1,k;m=hits[0];old_xml=m.group();slots=list(re.finditer(P,old_xml,re.S))
  assert ''.join(html.unescape(s[2].decode()) for s in slots)==old,k
  if len(slots)!=1:holds.append({'para_id':k,'reason':'multiple native text runs held for separate contextual slot mapping'});continue
  assert not re.search(rb'<w:(footnoteReference|hyperlink|fldChar|instrText)|<m:',old_xml),k
  assert all(reports[n][k,'old']['sha256']==H(old.encode()) and reports[n][k,'new']['sha256']==H(proposed.encode()) and not reports[n][k,'new']['truncated'] for n in reports),k
  s=slots[0];new_xml=old_xml[:s.start()]+s[1]+escape(proposed).encode()+s[3]+old_xml[s.end():];assert html.unescape(re.search(P,new_xml,re.S)[2].decode())==proposed
  replacements.append({'para_id':k,'old':old,'new':proposed,'old_sha256':H(old.encode()),'new_sha256':H(proposed.encode()),'old_xml':old_xml.decode(),'new_xml':new_xml.decode(),'old_xml_sha256':H(old_xml),'new_xml_sha256':H(new_xml),'audit':row['audit']})
  y=y[:m.start()]+new_xml+y[m.end():]
 inv=y
 for r in reversed(replacements):
  oldxml=r['old_xml'].encode();newxml=r['new_xml'].encode();assert inv.count(newxml)==1,r['para_id'];inv=inv.replace(newxml,oldxml,1)
 assert inv==x
 with zipfile.ZipFile(out,'w') as w:
  w.comment=z.comment
  for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
 with zipfile.ZipFile(out) as w:assert w.namelist()==z.namelist() and all(w.read(i)==z.read(i) for i in z.namelist() if i!='word/document.xml')
report={'status':'native scoped pilot; not full proof approval','base_sha256':H(base.read_bytes()),'candidate_sha256':H(out.read_bytes()),'replacement_count':len(replacements),'inverse_document_xml_byte_exact':True,'all_other_parts_exact':True,'replacements':replacements,'holds':holds,'model_report_sha256':H((D/'w18-batch01-models.json').read_bytes())}
(D/'w18-native-batch01-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));print({k:v for k,v in report.items() if k!='replacements'})
