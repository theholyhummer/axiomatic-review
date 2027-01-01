"""Strictly scoped Word text replacement and dry-run conflict detector.
Never changes source or main manuscript. No generic XML serialization.
Draft candidates must pass human/independent review and native visual/model gates
before being supplied to this tool. Cross-version D2 merge requires prior-source
lock validation in addition to target lock validation.
"""
from pathlib import Path
from lxml import etree as E
from xml.parsers import expat
from xml.sax.saxutils import escape
from difflib import SequenceMatcher
import hashlib,json,zipfile,sys,re,html
W="http://schemas.openxmlformats.org/wordprocessingml/2006/main";I="http://schemas.microsoft.com/office/word/2010/wordml"
NS={'w':W,'w14':I}; aid='{'+I+'}paraId'
H=lambda v:hashlib.sha256(v if isinstance(v,bytes) else v.encode()).hexdigest()
# Physically separated sections of second door. Protect every intervening/unrelated block.
RANGES=[('2DF4A8D8','3EC41C28'),('6C2E0240','7E455330')]
TEXT=re.compile(rb'(<w:t(?:\s+[^<>]*?)?>)([^<]*)(</w:t>)')
def scan(raw):
 p=expat.ParserCreate();stack=[];bounds={}
 def start(tag,attrs):
  if tag=='w:p':stack.append((attrs.get('w14:paraId'),p.CurrentByteIndex))
 def end(tag):
  if tag=='w:p':
   a,st=stack.pop();i=p.CurrentByteIndex
   if a:
    if a in bounds:raise ValueError('duplicate paragraph ID '+a)
    bounds[a]=(st,raw.index(b'>',i)+1 if raw[i:i+2]==b'</' else i)
 p.StartElementHandler=start;p.EndElementHandler=end;p.Parse(raw,True);return bounds

def native(raw):
 root=E.fromstring(raw);p=root.xpath('//w:body//w:p',namespaces=NS);i={x.get(aid):j for j,x in enumerate(p) if x.get(aid)}
 assert len(i)==sum(x.get(aid) is not None for x in p)
 text=lambda x:''.join(x.xpath('.//w:t/text()',namespaces=NS))
 spans=[(i[a],i[b]) for a,b in RANGES]
 protected=set()
 for lo,hi in spans:
  in_prelude=False
  for j in range(lo,hi):
   t=text(p[j]).strip()
   # A regular prelude is identified by actual title; freeze through proof title.
   if t=='تمهيد':in_prelude=True
   elif t in ['البرهان','البرهان:','المسلمات:','التعريفات:']:in_prelude=False
   if in_prelude and p[j].get(aid):protected.add(p[j].get(aid))
 return p,i,spans,protected,text

def replace_text_only(pbytes,old,new):
 matches=list(TEXT.finditer(pbytes));chunks=[html.unescape(x[2].decode()) for x in matches]
 if ''.join(chunks)!=old or not chunks:raise ValueError('unsupported paragraph markup or source mismatched')
 # Preserve original run boundaries for unchanged characters. Put new inserted text
 # in the first affected original run (or immediately adjoining run for append).
 owners=[]
 for j,c in enumerate(chunks):owners.extend([j]*len(c))
 out=['']*len(chunks)
 for tag,a,b,c,d in SequenceMatcher(None,old,new,autojunk=False).get_opcodes():
  if tag=='equal':
   for j,k in enumerate(range(a,b)):out[owners[k]]+=new[c+j]
  elif tag in ('insert','replace'):
   j=owners[a] if a<len(owners) else (owners[-1] if owners else 0)
   out[j]+=new[c:d]
 assert ''.join(out)==new
 raw=pbytes
 for m,t in reversed(list(zip(matches,out))):
  opening=m[1]
  enc=escape(t).encode()
  if t and (t[0].isspace() or t[-1].isspace()) and b'xml:space=' not in opening:
   opening=opening[:-1]+b' xml:space="preserve">'
  raw=raw[:m.start()]+opening+enc+m[3]+raw[m.end():]
 return raw

def apply(doc,packet,out=None):
 doc=Path(doc);ops=json.loads(Path(packet).read_text());checks=[];conflicts=[]
 with zipfile.ZipFile(doc) as z:
  raw=z.read('word/document.xml');bounds=scan(raw);p,i,spans,protected,gettext=native(raw)
  edits=[];seen=set()
  for op in ops['ops']:
   a=op['anchor']
   if a in seen:raise ValueError('duplicate op '+a)
   seen.add(a)
   if a not in i or a not in bounds:conflicts.append([a,'missing anchor']);continue
   k=i[a];before=gettext(p[k]);start,end=bounds[a];old_raw=raw[start:end]
   if not any(lo<=k<hi for lo,hi in spans) or a in protected:conflicts.append([a,'outside Bab2 or frozen prelude']);continue
   if before!=op['original'] or H(before)!=op['original_sha256']:conflicts.append([a,'changed text in target']);continue
   if op.get('original_raw_sha256') and H(old_raw)!=op['original_raw_sha256']:conflicts.append([a,'changed native XML in target']);continue
   if op.get('original_c14n_sha256') and H(E.tostring(p[k],method='c14n'))!=op['original_c14n_sha256']:conflicts.append([a,'changed serialized XML in target']);continue
   if op.get('insert_after_paragraphs'):conflicts.append([a,'insertion requires dedicated native insertion gate']);continue
   # No arbitrary nontext field/signature alteration; preserve all surrounding bytes.
   new_raw=replace_text_only(old_raw,before,op['new'])
   edits.append((start,end,old_raw,new_raw,a))
   checks.append({'anchor':a,'index':k,'old_raw_sha256':H(old_raw),'new_raw_sha256':H(new_raw),'old_text_sha256':H(before),'new_text_sha256':H(op['new'])})
  # Prior locks expected independently, even if contents on D2 changed unrelated to anchor.
  for x in ops.get('prior_locks',[]):
   a=x['anchor']
   if a not in i or H(gettext(p[i[a]]))!=x['text_sha256']:conflicts.append([a,'prior warrant changed or missing'])
  receipt={'input_sha256':H(doc.read_bytes()),'ops_checked':len(checks),'conflicts':conflicts,'checks':checks,'output_written':False}
  if conflicts or out is None:return receipt
  out=Path(out);assert out.resolve()!=doc.resolve() and not out.exists()
  new_raw=raw
  for l,r,old,new,a in sorted(edits,reverse=True):new_raw=new_raw[:l]+new+new_raw[r:]
  # Exact inverse verifies all nonedited native bytes. The unchanged ZIP members are byte-exact when decompressed.
  nb=scan(new_raw);inv=new_raw
  for _,_,old,new,a in sorted(edits,key=lambda x:nb[x[4]][0],reverse=True):
   l,r=nb[a];assert inv[l:r]==new;inv=inv[:l]+old+inv[r:]
  assert inv==raw
  np,ni,_,_,nt=native(new_raw);assert len(np)==len(p)
  expected={x['anchor']:x['new'] for x in ops['ops']}
  for pp,qq in zip(p,np):
   a=pp.get(aid);assert a==qq.get(aid)
   assert nt(qq)==expected.get(a,gettext(pp))
  with zipfile.ZipFile(out,'w') as w:
   for x in z.infolist():w.writestr(x,new_raw if x.filename=='word/document.xml' else z.read(x.filename))
  with zipfile.ZipFile(out) as zz:
   assert set(zz.namelist())==set(z.namelist())
   for n in z.namelist():
    if n!='word/document.xml':assert zz.read(n)==z.read(n)
  receipt.update(output_written=True,output_sha256=H(out.read_bytes()),native_inverse_exact=True,other_parts_identical=True)
 return receipt

if __name__=='__main__':
 if len(sys.argv) not in (3,4):raise SystemExit('isolated_merge.py WORD OPS [NEW_OUTPUT_DOCX]')
 print(json.dumps(apply(sys.argv[1],sys.argv[2],sys.argv[3] if len(sys.argv)>3 else None),ensure_ascii=False,indent=2))
