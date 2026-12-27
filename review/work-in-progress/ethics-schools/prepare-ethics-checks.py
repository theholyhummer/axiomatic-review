"""Prepare model input and Word excerpt for an already executed ethics native report.
Run on writable workspace; no main modifications. Report & actual candidate must match.
Usage: python ethics-schools-work/prepare-ethics-checks.py REPORT CANDIDATE DRAFT [DRAFT...]
Outputs beside report, names REPORT stem + '-model-input.json' and '-excerpt.docx'.
"""
from pathlib import Path
from zipfile import ZipFile
from copy import deepcopy
from lxml import etree as E
import sys,json,hashlib,gzip,base64,re
P=Path(sys.argv[1]);C=Path(sys.argv[2]);drafts=[Path(x) for x in sys.argv[3:]]
H=lambda b:hashlib.sha256(b).hexdigest();R=json.loads(P.read_text())
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';P14='{http://schemas.microsoft.com/office/word/2010/wordml}'
assert H(C.read_bytes())==R['candidate_sha']
with ZipFile(C) as z:
 raw=z.read('word/document.xml');fraw=z.read('word/footnotes.xml')
 assert H(raw)==R['new_document_sha'] and H(fraw)==R['new_footnotes_sha']
 root=E.fromstring(raw);notes=E.fromstring(fraw);body=root.find(W+'body')
 ids={p.get(P14+'paraId'):p for p in body.iter(W+'p') if p.get(P14+'paraId')}
 fn={p.get(W+'id'):p for p in notes if p.get(W+'id') is not None}
 texts=[]
 actual=lambda node:''.join(t.text or '' for t in node.iter(W+'t')).strip()
 for row in R['rows']:
  pid=row['pid'];txt=actual(ids[pid]);assert txt==row['text'] and H(txt.encode())==row['sha256'],pid
  refs=[t.get(W+'id') for t in ids[pid].iter(W+'footnoteReference')]
  assert refs==([str(row['footnote'])] if row['footnote'] else [])
  texts.append({'anchor':pid,'version':'native-exact','text':txt})
 for n,t in R['new_notes'].items():
  txt=actual(fn[n]);assert txt==t,n
  texts.append({'anchor':'footnote:'+n,'version':'native-exact','text':txt})
 # Prior independent drafts are separate from current exact IDs. Do not invent a
 # one-to-one alignment when a new proof group or objection was added.
 for d in drafts:
  for i,l in enumerate(d.read_text().splitlines(),1):
   t=l.strip()
   if t.startswith('#'):t=t.lstrip('#').lstrip()
   if t:texts.append({'anchor':f'{d.stem}:{i}','version':'prior-draft','text':t})
 model=P.with_name(P.stem+'-model-input.json');model.write_text(json.dumps(texts,ensure_ascii=False,indent=2))
 fragment=gzip.decompress(base64.b64decode(R['fragment_gzip_b64']))
 assert raw.count(fragment)==1
 def get(k):
  a=list(re.finditer(rb'<w:p(?=[ >])[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S));assert len(a)==1,(k,len(a));return a[0].group()
 prev=get(R['after']);nxt=get(R['next']);i=raw.index(prev)+len(prev)
 assert raw[i:i+len(fragment)]==fragment and raw[i+len(fragment):].lstrip().startswith(nxt)
 # Extract actual document fragment, preserving namespace context and final section properties.
 bodytag=re.search(rb'<w:body(?: [^>]*)?>',raw);assert bodytag
 closing=raw.rindex(b'</w:body>');sect=body.find(W+'sectPr');assert sect is not None
 sectxml=E.tostring(sect,encoding='UTF-8',with_tail=False)
 preview=raw[:bodytag.end()]+fragment+sectxml+raw[closing:]
 E.fromstring(preview)
 subset=E.Element(notes.tag,nsmap=notes.nsmap)
 for k,v in notes.attrib.items():subset.set(k,v)
 for n in notes:
  if n.get(W+'id') in R['new_notes'] or n.get(W+'id') in ['-1','0']:
   subset.append(deepcopy(n))
 newnotes=E.tostring(subset,encoding='UTF-8',xml_declaration=True,standalone=True)
 out=P.with_name(P.stem+'-excerpt.docx')
 with ZipFile(out,'w') as q:
  for it in z.infolist():q.writestr(deepcopy(it),preview if it.filename=='word/document.xml' else newnotes if it.filename=='word/footnotes.xml' else z.read(it.filename))
 print({'candidate_sha256':R['candidate_sha'],'actual_paragraphs':len(R['rows']),'actual_notes':len(R['new_notes']),'model_versions':len(texts),'excerpt':str(out),'warning':'Header bookmark may be absent in extracted preview; inspect full document before publication.'})
