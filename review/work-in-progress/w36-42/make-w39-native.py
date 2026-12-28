from pathlib import Path
from zipfile import ZipFile
import re,html,hashlib,json,sys
d=Path('w36-42-global');batch=sys.argv[1];prev=sys.argv[2];ledger=sys.argv[3]
src=d/prev
x=ZipFile(src).read('word/document.xml');a=json.load(open(d/ledger));sel=[]
WTPAT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
sha=lambda b:hashlib.sha256(b).hexdigest()
for r in a:
 if r['status']!='local':continue
 pid=r['id'];m=re.search(rb'<w:p\b[^>]*w14:paraId="'+pid.encode()+rb'"[^>]*>.*?</w:p>',x,re.S);assert m,pid
 raw=m.group();ss=[html.unescape((m[2] or b'').decode()) for m in re.finditer(WTPAT,raw,re.S)]
 assert ''.join(ss)==r['broad'],pid
 assert not re.search(rb'w:(?:drawing|pict|footnoteReference|hyperlink)|m:oMath',raw),pid
 new=['']*len(ss);k=next(i for i,s in enumerate(ss) if s)
 if r['after'].startswith(('اعتراض ','رد ')) and len(ss)>=2 and ss[k+1] and ':' in r['after']:
  j=r['after'].index(':');new[k]=r['after'][:j];new[k+1]=r['after'][j:]
 else:new[k]=r['after']
 sel.append({'id':pid,'old_slots':ss,'new_slots':new,'after':r['after']})
(d/f'native-w39-batch{batch}-selection.json').write_text(json.dumps({'base_sha256':sha(src.read_bytes()),'selected':sel},ensure_ascii=False,indent=2))
s=(d/'native-w38-batch06-apply.py').read_text().replace("w38-batch05-pilot-NOT-RELEASE.docx",prev).replace('w38-batch06',f'w39-batch{batch}').replace('from lxml import etree as ET','from lxml import etree as ET')
(d/f'native-w39-batch{batch}-apply.py').write_text(s)
