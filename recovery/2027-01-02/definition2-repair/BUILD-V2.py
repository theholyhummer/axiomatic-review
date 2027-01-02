from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from xml.parsers import expat
from copy import deepcopy,copy
import json,hashlib,base64
D=Path(__file__).resolve().parent;R=D.parent
SRC=R/'D2-recovered/01-CURRENT-WORKING-WORD.docx';OUT=D/'DEF2-V2-NATIVE-PREVIEW.docx'
N={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml'}
W='{'+N['w']+'}';A='{'+N['w14']+'}paraId';H=lambda x:hashlib.sha256(x.encode() if isinstance(x,str) else x).hexdigest();B=lambda x:base64.b64encode(x).decode()
def text(p):return ''.join(p.xpath('.//w:t/text()',namespaces=N))
def bounds(raw):
 p=expat.ParserCreate(namespace_separator='|');st=[];out={}
 def start(n,a):
  if n==N['w']+'|p':st.append((a.get(N['w14']+'|paraId'),p.CurrentByteIndex))
 def end(n):
  if n!=N['w']+'|p':return
  a,i=st.pop();j=p.CurrentByteIndex
  if a is not None:out[a]=(i,raw.index(b'>',j)+1 if raw[j:j+2]==b'</' else j)
 p.StartElementHandler=start;p.EndElementHandler=end;p.Parse(raw,True);return out
assert H(SRC.read_bytes())=='f68e3bca4bc386e00f6d99c573c2f9a7b3238db318b46ed2af9f88ae6222003a'
repl=json.load(open(D/'REWRITE-V2.json'))
with ZipFile(SRC) as z:
 raw=z.read('word/document.xml');dom=E.fromstring(raw);ps=dom.xpath('//w:body//w:p',namespaces=N);M={p.get(A):p for p in ps if p.get(A)};idx={p.get(A):i for i,p in enumerate(ps) if p.get(A)};bd=bounds(raw);ops=[]
 for a,t in repl.items():
  p=deepcopy(M[a]);before=text(p);n=[q for q in p.xpath('.//w:t',namespaces=N) if q.text];old=raw[slice(*bd[a])]
  if a in ('23407D61','7C16B944'):
   assert len(n)==2 and t.startswith(n[0].text);n[1].text=t[len(n[0].text):]
  else:
   assert len(n)==1;n[0].text=t
  assert text(p)==t
  new=E.tostring(p,encoding='UTF-8',with_tail=False)
  op=dict(operation_id='D2-DEF2-'+a,anchor=a,before=before,after=t,before_sha256=H(before),after_sha256=H(t),before_raw_sha256=H(old),after_raw_sha256=H(new),before_raw_b64=B(old),after_raw_b64=B(new),prev_anchor=next((x.get(A) for x in reversed(ps[:idx[a]]) if x.get(A)),None),next_anchor=next((x.get(A) for x in ps[idx[a]+1:] if x.get(A)),None))
  ops.append(op)
 new=raw
 for op in sorted(ops,key=lambda x:bd[x['anchor']][0],reverse=True):
  i,j=bd[op['anchor']];new=new[:i]+base64.b64decode(op['after_raw_b64'])+new[j:]
 inverse=new
 for op in reversed(ops):
  q=base64.b64decode(op['after_raw_b64']);assert inverse.count(q)==1;inverse=inverse.replace(q,base64.b64decode(op['before_raw_b64']),1)
 assert inverse==raw
 dm=E.fromstring(new);nm={p.get(A):p for p in dm.xpath('//w:body//w:p',namespaces=N) if p.get(A)};nb=bounds(new)
 assert list(nm)==list(M);assert all(raw[slice(*bd[a])]==new[slice(*nb[a])] for a in M if a not in repl)
 for op in ops:assert text(nm[op['anchor']])==op['after']
 with ZipFile(OUT,'w') as nz:
  for inf in z.infolist():nz.writestr(copy(inf),new if inf.filename=='word/document.xml' else z.read(inf.filename))
 with ZipFile(OUT) as nz:
  assert nz.testzip() is None
  assert all(nz.read(inf.filename)==z.read(inf.filename) for inf in z.infolist() if inf.filename!='word/document.xml')
 guards='58734D61 050ECFB2 2442934B 29195D7E 4D247BEC 7001088A 018EB59D 5AD9F118 7603143C 6F2C4A63 6AEFAC4F 0589E7A3 16881848 7E18413E 038BE57B 507B66AF 66B75950 5876BF22 1C4D79AA 63412634 5563829D 6596A630 5F726184 4213FC3D 13C09099 5D77E84A 5C174D40 04FB7F73 3F55012B 3B1AB6C6 0AE28FD7 30B4F0A4 28808CA3 66A00083 7535BDCD 7620374C 3EC1E9B8 302FFECD'.split()
 locks=[dict(anchor=a,role='downstream context' if a in ['7535BDCD','7620374C','3EC1E9B8','302FFECD'] else 'actual prior/local operative or context',text=text(M[a]),text_sha256=H(text(M[a])),raw_sha256=H(raw[slice(*bd[a])]),c14n_sha256=H(E.tostring(M[a],method='c14n'))) for a in guards]
 rec=dict(status='independent native candidate, fresh critiques pending; title wording not changed except corrected citation',base_sha256=H(SRC.read_bytes()),word_sha256=H(OUT.read_bytes()),raw_inverse_exact=True,all_original_ids_order_exact=True,all_out_of_scope_raw_exact=True,operations=ops,source_locks=locks,lean_sha256=H((D/'Bound.lean').read_bytes()))
 (D/'NATIVE-V2-RECEIPT.json').write_text(json.dumps(rec,ensure_ascii=False,indent=2));(D/'models-v2-input.json').write_text(json.dumps([{'anchor':q['anchor'],'version':v,'text':q[v]} for q in ops for v in ['before','after']],ensure_ascii=False,indent=2))
 print(rec['word_sha256'],len(ops),len(locks))
