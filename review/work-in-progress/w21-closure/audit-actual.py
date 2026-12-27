from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json,hashlib,re
D=Path(__file__).resolve().parent;src=D/'w21-native-style-candidate.docx';W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';P='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
z=ZipFile(src);root=E.fromstring(z.read('word/document.xml'));ids={r['id']:r['after_sha256'] for r in json.loads((D/'w21-model-final-manifest.json').read_text())['rows']};ps={p.get(P):p for p in root.iter(W+'p') if p.get(P) in ids};assert len(ps)==218
sh=lambda t:hashlib.sha256(t.encode()).hexdigest();txt=lambda p:''.join(t.text or '' for t in p.iter(W+'t'));flags=[]
for k,p in ps.items():
 t=txt(p);assert sh(t)==ids[k],(k,t[:100])
 for name,pat in [('forbidden','فحسب'),('deferral','دليل مستقل|دليل زائد|برهان مستقل|يحتاج.{0,15}برهان|يحتاج.{0,15}دليل'),('contrast','(?:ليس|ليست|لم|لا) [^.!؟؛]{1,130}(?:وإنما|وأنما| بل )'),('range','[٠-٩0-9][–-][٠-٩0-9]')]:
  if re.search(pat,t):flags.append({'id':k,'flag':name,'text':t})
audit={'sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'actual_text_count':len(ps),'all_exact_manifest':True,'flags':flags}
(D/'actual-audit.json').write_text(json.dumps(audit,ensure_ascii=False,indent=2));(D/'actual-text.json').write_text(json.dumps({k:txt(p) for k,p in ps.items()},ensure_ascii=False,indent=2));print(audit)
