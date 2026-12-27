import json,hashlib,xml.etree.ElementTree as E,zipfile,pathlib
D=pathlib.Path('colleague-w14-16'); old=D/'model-text-candidate.docx';out=D/'model-final-candidate.docx';m=json.load(open(D/'model-manifest.json'));b32=json.load(open(D/'batch32-minor-gates.json'));b33=json.load(open(D/'batch33-headings.json'));sh=lambda x:hashlib.sha256(x.encode()).hexdigest()
W='http://schemas.openxmlformats.org/wordprocessingml/2006/main';A='http://schemas.microsoft.com/office/word/2010/wordml';E.register_namespace('w',W);E.register_namespace('w14',A)
changes={a['anchor']:a['new'] for a in b32['rows']+b33['rows']}
for a in m['supplemental']:
 if a['batch'].startswith('batch30') and a['kind']=='inserted-final' and a['sequence']==2:
  assert a['text']==b32['replacement_override']['old'];a['text']=b32['replacement_override']['new'];a['sha256']=sh(a['text']);changes[a['id']]=a['text']
# A true native footnote reference has no visible w:t superscript. Retest that exact visible text.
for a in m['supplemental']:
 if a['kind']=='inserted-final' and any(c in a['text'] for c in '¹²³⁴'):
  a['text']=''.join(c for c in a['text'] if c not in '¹²³⁴');a['sha256']=sh(a['text']);changes[a['id']]=a['text']
b34=json.load(open(D/'batch34-split-stacked-local-references.json'))
b35=json.load(open(D/'batch35-w15-context-repairs.json'))
b36=json.load(open(D/'batch36-split-textual-internal-citations.json'))
b37=json.load(open(D/'batch37-w16-author-law-consistency.json'))
for x in b34['rows']+b34['replacement_overrides']+b35['rows']+b35['replacement_overrides']+b36['rows']+b36['replacement_overrides']+b37['rows']+b37['replacement_overrides']:
 changes[x['id']]=x['new']
 for a in m['supplemental']:
  if a['id']==x['id']:a['text']=x['new'];a['sha256']=sh(x['new'])
for r in m['rows']:
 if r['id'] in changes:r['new_sha']=sh(changes[r['id']]);r['kind']='heading corrected' if r['batch'] is None else 'revised';r['batch']='batch32-minor-gates' if r['id'] in {a['anchor'] for a in b32['rows']} else 'batch37-w16-author-law-consistency' if r['id'] in {a['id'] for a in b37['rows']} else 'batch36-split-textual-internal-citations' if r['id'] in {a['id'] for a in b36['rows']} else 'batch35-w15-context-repairs' if r['id'] in {a['id'] for a in b35['rows']} else 'batch34-split-stacked-local-references' if r['id'] in {a['id'] for a in b34['rows']} else 'batch33-headings'
with zipfile.ZipFile(old) as z:
 root=E.fromstring(z.read('word/document.xml'))
 for p in root.iter('{'+W+'}p'):
  k=p.get('{'+A+'}paraId')
  if k in changes:
   t=list(p.iter('{'+W+'}t'));assert len(t)==1;t[0].text=changes[k]
 for a in json.load(open(D/'native-insertion-ledger.json'))['entries']:
  for note in a.get('footnotes',[]):
   body=root.find('{'+W+'}body');p=E.SubElement(body,'{'+W+'}p',{'{'+A+'}paraId':note['paraId']});r=E.SubElement(p,'{'+W+'}r');t=E.SubElement(r,'{'+W+'}t');t.text=note['visible_text'];m['supplemental'].append({'id':note['paraId'],'batch':'native-footnote','kind':'inserted-final','paragraph_kind':'footnote','sequence':note['number'],'text':note['visible_text'],'sha256':note['sha256']})
  if not a.get('structural_heading'):continue
  body=root.find('{'+W+'}body');p=E.SubElement(body,'{'+W+'}p',{'{'+A+'}paraId':a['id']});r=E.SubElement(p,'{'+W+'}r');t=E.SubElement(r,'{'+W+'}t');t.text=a['visible_text'];m['supplemental'].append({'id':a['id'],'batch':'native-structural','kind':'inserted-final','paragraph_kind':'heading','sequence':a['sequence'],'text':a['visible_text'],'sha256':a['sha256']})
 with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED) as o:o.writestr('word/document.xml',E.tostring(root,encoding='utf-8'))
(D/'model-final-manifest.json').write_text(json.dumps(m,ensure_ascii=False,indent=1));print('corrected',len(changes))
