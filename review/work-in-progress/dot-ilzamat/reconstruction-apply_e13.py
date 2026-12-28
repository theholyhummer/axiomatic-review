import re,zipfile,copy,html,json,hashlib
from pathlib import Path
P=Path(__file__).parent
S=lambda b:hashlib.sha256(b).hexdigest()
host=P/'candidate-550ad-plus-EC-C5-Avicenna.docx';out=P/'candidate-550ad-plus-EC-C5-Avicenna-E13.docx'
s=json.loads((P/'e13-patch.json').read_text());d0=zipfile.ZipFile(host).read('word/document.xml');d=d0
pat=re.compile(rb'<w:p(?=\s)[^>]*w14:paraId="(7E1300[0-9A-F]{2})"[^>]*>.*?</w:p>',re.S)
p0={q.group(1).decode():q.group() for q in pat.finditer(d)}
assert len(p0)==73
txt=lambda p:html.unescape(b''.join(re.findall(rb'<w:t(?:\s[^>]*)?(?<!/)>(.*?)</w:t>',p,re.S)).decode())
patch=[];ledger=[]
for a,p in p0.items():
 old=txt(p); new=old
 if a in s['definition_proof_heading_ids']:
  new=old.replace('إثبات الحد: برهان التعريف:', 'برهان التعريف:').replace('إثبات انضباط الحد:', 'برهان التعريف:')
  assert 'برهان التعريف:' in new
 if a in s['replacements']:new=s['replacements'][a]
 if old==new:
  ledger.append({'anchor':a,'text':old,'disposition':'preserved; exact local reading; no source-role change needed in this narrow reconstruction'})
  continue
 t=list(re.finditer(rb'(<w:t(?:\s[^>]*)?(?<!/)>)(.*?)(</w:t>)',p,re.S));assert len(t)==1
 m=t[0];q=p[:m.start(2)]+html.escape(new,quote=False).encode()+p[m.end(2):];assert d.count(p)==1
 d=d.replace(p,q,1);patch.append((a,p,q));ledger.append({'anchor':a,'before':old,'after':new,'disposition':'definition heading or source-role repair'})
inv=d
for a,p,q in reversed(patch):
 assert inv.count(q)==1;inv=inv.replace(q,p,1)
assert inv==d0
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out,'w')as o:
 o.comment=z.comment
 for i in z.infolist():o.writestr(copy.copy(i), d if i.filename=='word/document.xml'else z.read(i.filename))
with zipfile.ZipFile(host)as z,zipfile.ZipFile(out)as o:assert [i for i in z.namelist()if z.read(i)!=o.read(i)]==['word/document.xml']
p1={q.group(1).decode():q.group() for q in pat.finditer(d)};assert set(p0)==set(p1)
# Actual all native E13 table cells are unchanged except text; inverse row bytes already guaranteed by full-document inverse.
# Enumerate the actual table ranges with numbered anchors; preserve actual geometry and rows.
def table_ranges(dx):
 out=[]
 for m in re.finditer(rb'<w:tbl(?=\s|>)[^>]*>.*?</w:tbl>',dx,re.S):
  ids=re.findall(rb'w14:paraId="(7E1300[0-9A-F]{2})"',m.group())
  if ids:out.append([i.decode() for i in ids])
 return out
tr0,tr1=table_ranges(d0),table_ranges(d);assert tr0==tr1
# Candidate model input with exact all final E13 paragraphs plus changed original versions.
inputs=[]
for a,p in p1.items():inputs.append({'anchor':a,'version':'final','text':txt(p)})
for a,p,q in patch:inputs.append({'anchor':a,'version':'before','text':txt(p)})
c5=json.loads((P/'c5-patch.json').read_text())
for r in c5['rows']:
 for k in ['before','after']:inputs.append({'anchor':r['anchor'],'version':'C5-'+k,'text':r[k]})
intro=json.loads((P/'avicenna-intro.json').read_text())
ir=json.loads((P/'avicenna-native-report.json').read_text())
inputs.append({'anchor':intro['anchor'],'version':'intro-old','text':ir['before_text']})
for version in ['first_draft','second_draft']:
 for a,t in zip([intro['anchor']]+intro['new_paragraph_ids'],intro[version]):
  inputs.append({'anchor':a,'version':version,'text':t})
(P/'C5-Avicenna-E13-model-input.json').write_text(json.dumps(inputs,ensure_ascii=False,indent=2))
report={'source_sha256':S(host.read_bytes()),'candidate_sha256':S(out.read_bytes()),'scope':'E13','all_73_actual_rows':True,'native_fitch_table_groups':tr0,'inverse_exact':True,'only_document_xml_changed':True,'changes':len(patch),'model_input_count':len(inputs),'ledger':ledger}
(P/'e13-native-reconstruction-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2))
print('E13 candidate',report['candidate_sha256'],'changes',len(patch),'tables',tr1,'models',len(inputs),flush=True)
