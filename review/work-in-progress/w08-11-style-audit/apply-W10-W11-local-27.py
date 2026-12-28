#!/usr/bin/env python3
"""Exact W08–11 B26 + local nonfinal W10/W11 candidates. Drafts in restored output directory; no proof-explanation signals modified."""
import sys,os,json,re,io,html,hashlib,copy
from pathlib import Path
from zipfile import ZipFile
from xml.sax.saxutils import escape
from lxml import etree
sha=lambda b:hashlib.sha256(b).hexdigest()
PAT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
def slots(b):return [html.unescape((m[2]or b'').decode()) for m in re.finditer(PAT,b,re.S)]
assert len(sys.argv)==3,'python apply-W10-W11-local.py ORIGINAL_BASE RESTORED_DIR'
base=Path(sys.argv[1]);d=Path(sys.argv[2]);src=d/'native-style-b26.docx'
assert sha(base.read_bytes())=='38382a6246d335ae4376d88e7f5c1be74e4adc7dde369094be4bc91263f9c6d4'
cur=src.read_bytes();assert sha(cur)=='8de5f3c9176135ab85339e3b7cc06b8186cbcd83247bfe4754784a15400a9de9'
with ZipFile(io.BytesIO(cur)) as z:curxml=z.read('word/document.xml')
with ZipFile(base) as z:base_original=z.read('word/document.xml')
def zip_from_xml(z,y):
 mem=io.BytesIO()
 with ZipFile(mem,'w') as w:
  w.comment=z.comment
  for item in z.infolist():w.writestr(copy.copy(item),y if item.filename=='word/document.xml' else z.read(item.filename))
 return mem.getvalue()

def rawpara(x,k):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',x,re.S);assert m,k;return m.group()
allrows=[]
for name,fn in [('W10','W10-draft.tsv'),('W11-prefix','W11-prefix-draft.tsv'),('W11-mt','W11-m2-definition-draft.tsv')]:
 draft=(d/fn).read_text()
 rows=[];oldxml=curxml
 dp=dict(l.split('\t',1) for l in draft.strip().splitlines())
 assert len(dp)=={'W10':17,'W11-prefix':7,'W11-mt':3}[name]
 if name=='W10':dp['3A1DAF57']=dp['3A1DAF57'].replace('من جهة كونها عين الرفع المفروض','من جهة تعيّنها بالصورة التي فرض رفعها')
 for k,v in dp.items():
  old=rawpara(curxml,k);orig=rawpara(base_original,k);sl=slots(old);ns=['']*len(sl);ns[next(i for i,x in enumerate(sl)if x)]=v;it=iter(ns)
  assert b'footnoteReference' not in old and b'<m:oMath' not in old
  def sub(m):
   val=next(it);prev=html.unescape((m[2]or b'').decode())
   if val==prev:return m.group()
   if m[4]:assert not val;return m.group()
   st=m[1]
   if val and (val[0].isspace()or val[-1].isspace())and b'xml:space='not in st:st=st[:-1]+b' xml:space="preserve">'
   return st+escape(val).encode()+m[3]
  new=re.sub(PAT,sub,old,flags=re.S);assert ''.join(slots(new))==v
  curxml=curxml.replace(old,new,1);rows.append({'anchor':k,'prior_differs':slots(old)!=slots(orig),'base_text':''.join(slots(orig)),'before':''.join(sl),'after':v,'old_xml_sha256':sha(old),'new_xml_sha256':sha(new),'old_xml':old.decode(),'new_xml':new.decode()})
 undo=curxml
 for r in reversed(rows):undo=undo.replace(r['new_xml'].encode(),r['old_xml'].encode(),1)
 assert undo==oldxml;etree.fromstring(curxml)
 with ZipFile(io.BytesIO(cur)) as z:
  result=zip_from_xml(z,curxml)
  with ZipFile(io.BytesIO(result)) as w:assert w.testzip() is None and all(w.read(k)==z.read(k) for k in z.namelist() if k!='word/document.xml')
 expected={'W10':'6df41c0bda03ac57f2dd57d9eca6d38b1c4a72a0a02c27acbdd3a631668d2df8','W11-prefix':'2a2047ac53e6538a633942b50f0992fdbdb4c890bbdd2524297ca9e980ade0e8','W11-mt':'3dcd9522cc147bda05d58b6099b90f230df41692c17e2c4c5f09b56467760f77'}[name]
 assert sha(result)==expected,(name,sha(result),expected)
 out=d/(name+'-candidate-NOT-FINAL.docx');assert not out.exists();out.write_bytes(result)
 report={'status':'isolated nonfinal; W10 firstness and W11 global theorem held. No proof-explanation signals changed.','base_sha256':sha(cur),'candidate_sha256':sha(result),'inverse_exact':True,'other_parts_exact':True,'rows':rows}
 (d/(name+'-native-report.json')).write_text(json.dumps(report,ensure_ascii=False,indent=2))
 (d/(name+'-model-input.json')).write_text(json.dumps([{'anchor':r['anchor'],'version':p,'text':r[p]} for r in rows for p in ('before','after')],ensure_ascii=False,indent=2))
 allrows.extend(rows);print(name,sha(result),len(rows),[r['anchor'] for r in rows if r['prior_differs']],flush=True);cur=result
(d/'local-27-model-input.json').write_text(json.dumps([{'anchor':r['anchor'],'version':p,'text':r[p]} for r in allrows for p in ('before','after')],ensure_ascii=False,indent=2))
