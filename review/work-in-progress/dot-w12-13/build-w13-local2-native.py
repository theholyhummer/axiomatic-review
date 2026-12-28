#!/usr/bin/env python3
import argparse,copy,hashlib,html,json,re
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from xml.sax.saxutils import escape
a=argparse.ArgumentParser();a.add_argument('--base',required=True);a.add_argument('--output',required=True);a.add_argument('--base-sha',required=True);a=a.parse_args()
src=Path(a.base);dest=Path(a.output);assert src.resolve()!=dest.resolve() and not dest.exists()
D=Path(__file__).parent;pack=json.loads((D/'w13-local-mediation-section2-two-locked.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src.read_bytes())==a.base_sha
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';P='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
ids={r['id']:r for r in pack['rows']};assert len(ids)==2
WP=re.compile(rb'<w:p\b[^>]*w14:paraId="('+b'|'.join(k.encode() for k in ids)+rb')"[^>]*>.*?</w:p>',re.S)
WT=re.compile(rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)',re.S)
def slots(x):return [html.unescape((m[2] or b'').decode()) for m in WT.finditer(x)]
with ZipFile(src) as z:
 doc=z.read('word/document.xml');root=E.fromstring(doc,parser=E.XMLParser(huge_tree=True));by={p.get(P):p for p in root.iter(W+'p') if p.get(P)}
 def text(a):return ''.join(x.text or '' for x in by[a].iter(W+'t'))
 for k,v in pack['base']['sources'].items():assert sha(text(k).encode())==v['text_sha256'],k
 edits={}
 def change(m):
  k=m[1].decode();old=m.group();lock=pack['base']['old'][k];row=ids[k]
  assert not lock['protected'] and not any(E.QName(q).localname=='sdt' for q in by[k].iterancestors())
  assert sha(old)==lock['raw_sha256'] and ''.join(slots(old))==lock['text'],k
  s=slots(old);nz=[i for i,v in enumerate(s) if v];assert nz,(k,s)
  after=row['after'];counter=-1
  cuts=[m.end() for m in re.finditer(r'\. ',after)][:len(nz)-1]
  assert len(cuts)==len(nz)-1,(k,cuts)
  bounds=[0]+cuts+[len(after)];news={j:after[bounds[i]:bounds[i+1]] for i,j in enumerate(nz)}
  def sub(t):
   nonlocal counter
   counter+=1
   if counter not in news:return t.group()
   value=news[counter]
   assert t[1] and t[3]
   op=t[1]
   if (value[0].isspace() or value[-1].isspace()) and b'xml:space=' not in op:op=op[:-1]+b' xml:space="preserve">'
   return op+escape(value).encode()+t[3]
  new=WT.sub(sub,old);assert ''.join(slots(new))==after
  edits[k]=(old,new);return new
 newdoc=WP.sub(change,doc);assert set(edits)==set(ids);assert WP.sub(lambda m:edits[m[1].decode()][0],newdoc)==doc
 rr=E.fromstring(newdoc,parser=E.XMLParser(huge_tree=True));newby={p.get(P):p for p in rr.iter(W+'p') if p.get(P)}
 assert len(by)==len(newby) and set(by)==set(newby)
 for k,r in ids.items():assert ''.join(x.text or '' for x in newby[k].iter(W+'t'))==r['after']
 with ZipFile(dest,'w') as out:
  out.comment=z.comment
  for i in z.infolist():out.writestr(copy.copy(i),newdoc if i.filename=='word/document.xml' else z.read(i.filename))
 with ZipFile(dest) as out:assert out.testzip() is None and all(out.read(k)==z.read(k) for k in z.namelist() if k!='word/document.xml')
 report={'base_sha256':sha(src.read_bytes()),'candidate_sha256':sha(dest.read_bytes()),'doc_before':sha(doc),'doc_after':sha(newdoc),'all_other_parts_exact':True,'inverse_exact':True,'rows':[{**ids[k],'old_xml':edits[k][0].decode(),'new_xml':edits[k][1].decode(),'before':pack['base']['old'][k]['text']} for k in ids],'protected_sdt_edited':0}
 (dest.parent/(dest.name+'.report.json')).write_text(json.dumps(report,ensure_ascii=False,indent=2))
 model=[{'anchor':k,'version':v,'text':t} for k in ids for v,t in [('before',pack['base']['old'][k]['text']),('after',ids[k]['after'])]]
 (dest.parent/(dest.name+'.model-input.json')).write_text(json.dumps(model,ensure_ascii=False,indent=2))
 print(report['candidate_sha256'],report['doc_after'],len(edits))
