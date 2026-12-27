# Isolated native Husserl closure patch. No main publication.
import re,hashlib,zipfile,json,html,sys,copy
from pathlib import Path
from lxml import etree as E
sha=lambda b:hashlib.sha256(b).hexdigest()
d=Path(__file__).parent; base=Path(sys.argv[1]); dest=Path(sys.argv[2]); plan=json.loads((d/'husserl-closure-style-patch.json').read_text())
assert sha(base.read_bytes())==plan['base_sha']
z=zipfile.ZipFile(base); old=z.read('word/document.xml'); changes=[]
def para(a):
 m=re.search(rb'<w:p\b[^>]*w14:paraId="'+a.encode()+rb'"[^>]*>.*?</w:p>',old,re.S);assert m,a;return m
for p in plan['changes']:
 m=para(p['anchor']);raw=m.group();assert sha(raw)==p['raw_sha256']
 ts=list(re.finditer(rb'<w:t(?:\s[^>/]*)?>(.*?)</w:t>',raw,re.S));assert len(ts)==1,p['anchor'];t=ts[0];assert html.unescape(t[1].decode())==p['old']
 new=raw[:t.start(1)]+html.escape(p['new']).encode()+raw[t.end(1):]
 changes.append((m.start(),m.end(),raw,new,p['anchor']))
# Internal section titles follow Normal, stable anchors, no outline/TOC and nonbold (all already Normal).
for i,a,t in plan['format_only_heading_rows']:
 m=para(a);raw=m.group()
 new=raw.replace(b'<w:b w:val="1"/>',b'<w:b w:val="0"/>').replace(b'<w:bCs w:val="1"/>',b'<w:bCs w:val="0"/>').replace(b'<w:b/>',b'<w:b w:val="0"/>').replace(b'<w:bCs/>',b'<w:bCs w:val="0"/>')
 assert b'<w:pStyle w:val="Normal"/>' in new and b'<w:outlineLvl w:val="9"/>' in new,a
 assert new!=raw,a
 changes.append((m.start(),m.end(),raw,new,a))
changes.sort();out=[];last=0;inv=[];pos=0
for a,b,raw,new,pid in changes:
 assert a>=last
 out.extend([old[last:a],new]);pos+=a-last;inv.append((pos,pos+len(new),raw,pid));pos+=len(new);last=b
out.append(old[last:]);newdoc=b''.join(out);t=newdoc
for a,b,raw,pid in reversed(inv):t=t[:a]+raw+t[b:]
assert t==old;E.fromstring(newdoc)
if '--dry' in sys.argv:print('DRY',len(changes),sha(newdoc));sys.exit()
with zipfile.ZipFile(dest,'w') as w:
 for info in z.infolist():w.writestr(copy.copy(info),newdoc if info.filename=='word/document.xml' else z.read(info.filename))
with zipfile.ZipFile(dest) as q:
 assert q.testzip() is None;assert q.read('word/document.xml')==newdoc
 assert all(q.read(k)==z.read(k) for k in z.namelist() if k!='word/document.xml')
report={'candidate_sha':sha(dest.read_bytes()),'document_before':sha(old),'document_after':sha(newdoc),'changed_text':len(plan['changes']),'format_only':len(plan['format_only_heading_rows']),'inverse_exact':True,'anchors':[x[-1] for x in changes]}
(dest.parent/'husserl-closure-native-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));print(report)
