from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from xml.sax.saxutils import escape
import re,json,hashlib,html,sys,copy
D=Path('w23-25-recovery');src=Path('broad-recovery/broad-7a283dd2.docx');out=D/'w24-native-existing-pilot.docx'
sha=lambda b:hashlib.sha256(b).hexdigest();sh=lambda s:sha(s.encode())
assert sha(src.read_bytes())=='7a283dd2a3182342c1f9ded30f97a9d14ca5ce112cd966045d17e5f2d2df4018'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
PAT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
files=sorted((D/'final-patch-ledger').glob('w24-batch*.json')) or sorted(D.glob('w24-batch*.json'))
assert len(files)==4;files.append(D/'w24-quarantine.json');files.append(D/'w24-joint.json')
rows={r['id']:r for file in files for r in json.load(open(file))['rows']};assert len(rows)==92
locks={k:{'old_sha':r['old_sha256']} for k,r in rows.items()}
# Only explicit independently reviewed model and source approval list, supplied after final model gates.
approved=json.load(open(sys.argv[1]));assert set(approved)<=set(rows)
assert len(set(approved))==len(approved)
with ZipFile(src) as z:
 x=z.read('word/document.xml');root=E.fromstring(x);paras={p.get(A):p for p in root.iter(W+'p') if p.get(A) in set(rows)}
 def text(p):return ''.join(t.text or '' for t in p.iter(W+'t'))
 changes={};holds=[];geometry={}
 for k,r in rows.items():
  if k not in approved:holds.append({'id':k,'reason':'not yet approved'});continue
  p=paras[k];t=text(p);s=r['new'];assert sh(t)==locks[k]['old_sha'];assert t==r['old']
  assert ([n.get(W+'id') for n in p.iter(W+'footnoteReference')]==['175'] if k=='3D82D66C' else not list(p.iter(W+'footnoteReference')));assert not list(p.iter('{http://schemas.openxmlformats.org/officeDocument/2006/math}oMath'))
  wt=list(p.iter(W+'t'));ss=[a.text or '' for a in wt];non=[i for i,s0 in enumerate(ss) if s0];assert ''.join(ss)==r['old']
  styles=[E.tostring(wt[i].getparent().find(W+'rPr')) if wt[i].getparent().find(W+'rPr') is not None else b'' for i in non]
  normalized=[]
  for i in non:
   rp=wt[i].getparent().find(W+'rPr')
   if rp is None:normalized.append(b'');continue
   rp=copy.deepcopy(rp)
   for a in rp.iter(W+'rFonts'):a.attrib.pop(W+'hint',None)
   normalized.append(E.tostring(rp))
  if k=='3D82D66C':
   assert len(non)==2 and len(ss)==3;split=s.index('. ففي');ns=[s[:split+1],s[split+1:],''];assert ss[1].startswith(' ') and ns[1].startswith(' ')
  elif len(set(normalized))==1:
   ns=[s if i==non[0] else '' if i in non else a for i,a in enumerate(ss)]
  else:
   holds.append({'id':k,'reason':'native distinct runs await explicit style decision','slots':ss,'styles':[v.decode() for v in set(normalized)]});continue
  assert ''.join(ns)==s,(k,ns,s)
  tr=next((a for a in p.iterancestors() if a.tag==W+'tr'),None)
  if tr is not None:
   geometry[k]={'cells':len(tr.findall(W+'tc')),'row_sha256':sha(E.tostring(tr.find(W+'trPr'))) if tr.find(W+'trPr') is not None else None,'cell_props_sha256':[sha(E.tostring(c.find(W+'tcPr'))) if c.find(W+'tcPr') is not None else None for c in tr.findall(W+'tc')]}
  changes[k]=(ss,ns,r)
 targets=b'|'.join(k.encode() for k in changes);assert targets
 P=re.compile(rb'<w:p\b[^>]*w14:paraId="('+targets+rb')"[^>]*>.*?</w:p>',re.S)
 matches=list(P.finditer(x));assert len(matches)==len(changes) and len({m[1] for m in matches})==len(changes)
 edits=[];parts=[];last=0
 for m in matches:
  k=m[1].decode();ss,ns,r=changes[k];raw=m.group();rawslots=[html.unescape((a[2] or b'').decode()) for a in re.finditer(PAT,raw,re.S)];assert rawslots==ss,(k,rawslots,ss)
  it=iter(ns)
  def sub(a):
   val=next(it);old=html.unescape((a[2] or b'').decode())
   if val==old:return a.group()
   if a[4]:assert not val;return a.group()
   return a[1]+escape(val).encode()+a[3]
  new=re.sub(PAT,sub,raw,flags=re.S);assert ''.join(html.unescape((a[2] or b'').decode()) for a in re.finditer(PAT,new,re.S))==r['new']
  parts.append(x[last:m.start()]);parts.append(new);edits.append((raw,new,k));last=m.end()
 parts.append(x[last:]);y=b''.join(parts)
 back=[];last=0
 for m,(old,new,k) in zip(P.finditer(y),edits):
  assert m[1].decode()==k and m.group()==new;back.append(y[last:m.start()]);back.append(old);last=m.end()
 back.append(y[last:]);assert b''.join(back)==x
 nroot=E.fromstring(y);nparas={p.get(A):p for p in nroot.iter(W+'p') if p.get(A) in set(changes)}
 for k,(ss,ns,r) in changes.items():assert text(nparas[k])==r['new']
 with ZipFile(out,'w') as o:
  for info in z.infolist():o.writestr(copy.copy(info),y if info.filename=='word/document.xml' else z.read(info.filename))
 with ZipFile(out) as o:
  assert o.testzip() is None;assert set(o.namelist())==set(z.namelist());assert all(o.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
 report={'base_sha256':sha(src.read_bytes()),'candidate_sha256':sha(out.read_bytes()),'changed_count':len(changes),'holds':holds,'exact_inverse_document_xml':True,'other_zip_parts_byte_identical':True,'geometry':geometry,'changes':[{'id':k,'old_sha':sh(''.join(ss)),'new_sha':sh(r['new'])} for k,(ss,ns,r) in changes.items()],'note':'native existing paragraph pilot only; new signals/footnotes not yet inserted; not final manuscript'}
 (D/'w24-native-existing-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=1));print('native changes',len(changes),'holds',len(holds),'geometry',len(geometry))
