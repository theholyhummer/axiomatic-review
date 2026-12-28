#!/usr/bin/env python3
import argparse,copy,hashlib,html,json,re
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from xml.sax.saxutils import escape
p=argparse.ArgumentParser();p.add_argument('--base',required=True);p.add_argument('--pack',required=True);p.add_argument('--output',required=True);a=p.parse_args()
src=Path(a.base);dest=Path(a.output);assert src.resolve()!=dest.resolve() and not dest.exists()
pack=json.loads(Path(a.pack).read_text());sha=lambda b:hashlib.sha256(b).hexdigest()
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';P='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
ids={r['id']:r for r in pack['rows']};assert len(ids)==len(pack['rows'])
RX=re.compile(rb'<w:p\b[^>]*w14:paraId="('+b'|'.join(k.encode()for k in ids)+rb')"[^>]*>.*?</w:p>',re.S)
WT=re.compile(rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)',re.S)
def slots(x):return [html.unescape((m[2]or b'').decode())for m in WT.finditer(x)]
with ZipFile(src)as z:
 doc=z.read('word/document.xml');tree=E.fromstring(doc,parser=E.XMLParser(huge_tree=True))
 by={q.get(P):q for q in tree.iter(W+'p')if q.get(P)}
 for k,v in pack['source_locks'].items():assert sha(''.join(q.text or ''for q in by[k].iter(W+'t')).encode()) in [v['text_sha'],*v.get('alt_text_sha',[])],k
 edits={}
 def edit(m):
  k=m[1].decode();old=m.group();r=ids[k];assert sha(old)==r['raw_sha'] and ''.join(slots(old))==r['old'],k
  assert not any(E.QName(q).localname=='sdt'for q in by[k].iterancestors()),k
  nz=[i for i,v in enumerate(slots(old))if v];assert len(nz)==1,(k,nz)
  after=r['after'];i=-1
  def sub(t):
   nonlocal i
   i+=1
   if i!=nz[0]:return t.group()
   assert t[1]and t[3]
   op=t[1]
   if (after[0].isspace()or after[-1].isspace())and b'xml:space='not in op:op=op[:-1]+b' xml:space="preserve">'
   return op+escape(after).encode()+t[3]
  new=WT.sub(sub,old);assert ''.join(slots(new))==after
  edits[k]=(old,new);return new
 d=RX.sub(edit,doc);assert set(edits)==set(ids)
 assert RX.sub(lambda m:edits[m[1].decode()][0],d)==doc
 E.fromstring(d,parser=E.XMLParser(huge_tree=True))
 with ZipFile(dest,'w')as out:
  out.comment=z.comment
  for i in z.infolist():out.writestr(copy.copy(i),d if i.filename=='word/document.xml'else z.read(i.filename))
 with ZipFile(dest)as out:
  assert out.testzip()is None and all(out.read(k)==z.read(k)for k in z.namelist()if k!='word/document.xml')
 report={'base':sha(src.read_bytes()),'candidate':sha(dest.read_bytes()),'doc_before':sha(doc),'doc_after':sha(d),'rows':[dict(id=k,old_xml=edits[k][0].decode(),new_xml=edits[k][1].decode(),before=ids[k]['old'],after=ids[k]['after'])for k in ids],'inverse_exact':True,'other_parts_exact':True,'protected_edits':0}
 Path(str(dest)+'.report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2))
 models=[dict(anchor=k,version=v,text=t)for k in ids for v,t in [('before',ids[k]['old']),('after',ids[k]['after'])]]
 Path(str(dest)+'.model-input.json').write_text(json.dumps(models,ensure_ascii=False,indent=2))
 print(report['candidate'],len(edits),flush=True)
