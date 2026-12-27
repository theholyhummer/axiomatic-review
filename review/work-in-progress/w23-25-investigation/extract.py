from zipfile import ZipFile
from lxml import etree as E
import json
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
for name,f in [('source','recovery/r2.docx'),('reviewed','recovery/r2-reviewed.docx'),('broad','broad-recovery/broad-7a283dd2.docx')]:
 with ZipFile(f) as z:r=E.fromstring(z.read('word/document.xml'))
 pp=[(p.get(A),''.join(t.text or '' for t in p.iter(W+'t'))) for p in r.iter(W+'p') if p.get(A)]; idseq=['629B699D','02296E1E','54C558E0','5FC88AC7'];idx=[next(i for i,p in enumerate(pp) if p[0]==k) if any(x[0]==k for x in pp) else None for k in idseq];
 for j in range(3):
  a=idx[j];b=idx[j+1] if j<2 else (idx[3]+1 if idx[3] is not None else next(i for i,p in enumerate(pp) if i>a and ('الوصل / المُبرهنة' in p[1] or 'الوصل ٢٦'==p[1])))
  scope={k:v for k,v in pp[a:b] if v.strip()};print(name,23+j,len(scope));json.dump(scope,open(f'w23-25-recovery/w{23+j}-{name}.json','w'),ensure_ascii=False,indent=1)
  open(f'w23-25-recovery/w{23+j}-{name}.tsv','w').write('\n'.join(k+'\t'+v for k,v in scope.items()))
