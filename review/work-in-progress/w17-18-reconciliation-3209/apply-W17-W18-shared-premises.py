from pathlib import Path
from zipfile import ZipFile
from xml.sax.saxutils import escape
from lxml import etree as E
import json,hashlib,re,html,copy,sys
d=Path(__file__).parent;src=Path(sys.argv[1]);out=Path(sys.argv[2]);assert not out.exists()
p=json.loads((d/'shared-premise-closure-patch.json').read_text());sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src.read_bytes())==p['base_sha256']
PAT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
def slots(b):return [html.unescape((m[2]or b'').decode()) for m in re.finditer(PAT,b,re.S)]
def rawpara(x,k):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',x,re.S);assert m,k;return m.group()
with ZipFile(src) as z:
 x=z.read('word/document.xml');assert sha(x)==p['xml_before'];new=x;inverse=[];protected={a:rawpara(x,a) for a in p['protected_proof_explanation']}
 for a in ['77A20004','7FD2DFA1','222E4B41','7B1F6E2E']:
  raw=rawpara(x,a);assert ''.join(slots(raw))==p['source_locks']['recovery/r2-reviewed.docx'][a]['text'],a
 for row in p['rows']:
  k=row['anchor'];raw=rawpara(new,k);assert sha(raw)==row['old_xml_sha256'];assert slots(raw)==row['old_slots']
  it=iter(row['new_slots'])
  def sub(m):
   val=next(it);prev=html.unescape((m[2]or b'').decode())
   if val==prev:return m.group()
   assert not m[4];return m[1]+escape(val).encode()+m[3]
  nn=re.sub(PAT,sub,raw,flags=re.S);assert sha(nn)==row['new_xml_sha256'];assert ''.join(slots(nn))==row['new']
  new=new.replace(raw,nn,1);inverse.append((raw,nn))
 undo=new
 for raw,nn in reversed(inverse):undo=undo.replace(nn,raw,1)
 assert undo==x and sha(new)==p['xml_after']
 assert all(rawpara(new,a)==raw for a,raw in protected.items());E.fromstring(new)
 with ZipFile(out,'w') as w:
  w.comment=z.comment
  for info in z.infolist():w.writestr(copy.copy(info),new if info.filename=='word/document.xml' else z.read(info.filename))
 with ZipFile(out)as w:assert w.testzip() is None and all(w.read(k)==z.read(k) for k in z.namelist() if k!='word/document.xml')
assert sha(out.read_bytes())==p['candidate_sha256']
(out.parent/'shared-premise-model-input.json').write_text(json.dumps([{'anchor':r['anchor'],'version':side,'text':r[side]}for r in p['rows']for side in ('old','new')],ensure_ascii=False,indent=2))
(out.parent/'shared-premise-native-report.json').write_text(json.dumps({'candidate_sha256':p['candidate_sha256'],'source_sha256':p['base_sha256'],'rows':4,'source_locks_verified':4,'protected_explanation_paragraphs_exact':17,'inverse_exact':True,'other_parts_byte_exact':True},indent=2))
print(p['candidate_sha256'],4)
