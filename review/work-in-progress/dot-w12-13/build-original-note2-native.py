#!/usr/bin/env python3
import argparse,copy,hashlib,json,re,html
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from xml.sax.saxutils import escape
p=argparse.ArgumentParser();p.add_argument('--base',required=True);p.add_argument('--base-sha',required=True);p.add_argument('--output',required=True);a=p.parse_args()
src=Path(a.base);dest=Path(a.output);sha=lambda x:hashlib.sha256(x).hexdigest();assert src.resolve()!=dest.resolve() and not dest.exists();assert sha(src.read_bytes())==a.base_sha
D=Path(__file__).parent;pack=json.loads((D/'actual-3-original-note-audit.json').read_text());rows={r['id']:r for r in pack['rows']}
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';P='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
RX=re.compile(rb'<w:footnote\b[^>]*w:id="('+b'|'.join(k.encode() for k in rows)+rb')"[^>]*>.*?</w:footnote>',re.S)
WT=re.compile(rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)',re.S)
def slots(x):return [html.unescape((m[2] or b'').decode()) for m in WT.finditer(x)]
with ZipFile(src) as z:
 doc=z.read('word/document.xml');foot=z.read('word/footnotes.xml');tree=E.fromstring(doc,parser=E.XMLParser(huge_tree=True));fn=E.fromstring(foot,parser=E.XMLParser(huge_tree=True));by={q.get(P):q for q in tree.iter(W+'p') if q.get(P)}
 for v in list(rows.values())+[pack['retain']]:
  p=by[v['owner']];assert not any(E.QName(x).localname=='sdt' for x in p.iterancestors())
  assert [q.get(W+'id') for q in p.iter(W+'footnoteReference')]==[v['id']]
  f=next(n for n in fn.findall(W+'footnote') if n.get(W+'id')==v['id']);assert [q.get(P) for q in f.findall(W+'p')]==[v['anchor']]
  m=re.search(rb'<w:footnote\b[^>]*w:id="'+v['id'].encode()+rb'"[^>]*>.*?</w:footnote>',foot,re.S);assert m and sha(m.group())==v['raw_sha256']
 edits={}
 def ed(m):
  k=m[1].decode();v=rows[k];old=m.group();s=slots(old);assert s==v['old_slots']
  i=-1
  def sub(t):
   nonlocal i
   i+=1
   if i==0:return t.group()
   new=v['second'] if i==1 else ''
   assert t[1] is not None or not new
   if t[4]:return t.group()
   return t[1]+escape(new).encode()+t[3]
  new=WT.sub(sub,old);assert ''.join(slots(new))==' '+v['second'];edits[k]=(old,new);return new
 after=RX.sub(ed,foot);assert set(edits)==set(rows);assert RX.sub(lambda m:edits[m[1].decode()][0],after)==foot
 E.fromstring(after,parser=E.XMLParser(huge_tree=True))
 with ZipFile(dest,'w') as out:
  out.comment=z.comment
  for fi in z.infolist():out.writestr(copy.copy(fi),after if fi.filename=='word/footnotes.xml' else z.read(fi.filename))
 with ZipFile(dest) as out:assert out.testzip() is None and all(out.read(k)==z.read(k) for k in z.namelist() if k!='word/footnotes.xml')
 report={'candidate_sha256':sha(dest.read_bytes()),'base_sha256':a.base_sha,'document_preserved':True,'footnote_inverse_exact':True,'notes':[{'id':k,'before':edits[k][0].decode(),'after':edits[k][1].decode()}for k in rows],'retained_note':pack['retain']}
 (dest.parent/(dest.name+'.report.json')).write_text(json.dumps(report,ensure_ascii=False,indent=2))
 inputs=[{'anchor':v['anchor'],'version':label,'text':t} for v in rows.values() for label,t in [('before',''.join(v['old_slots'])),('first',v['first']),('after',v['second'])]]
 f=next(n for n in fn.findall(W+'footnote') if n.get(W+'id')==pack['retain']['id']);inputs.append({'anchor':pack['retain']['anchor'],'version':'retained','text':''.join(q.text or '' for q in f.iter(W+'t'))})
 (dest.parent/(dest.name+'.model-input.json')).write_text(json.dumps(inputs,ensure_ascii=False,indent=2));print(report['candidate_sha256'],len(rows),len(inputs))
