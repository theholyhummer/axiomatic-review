import re,json
from pathlib import Path
p=Path(__file__).resolve().parent
notes=json.loads((p/'notes.json').read_text());items=[]
for part in ['draft','host']:
 for ver in ['A','B']:
  for i,line in enumerate((p/f'{part}-{ver}.txt').read_text().splitlines(),1):
   role,s=line.split('|',1)
   if role in ('H','SH'):continue
   s=re.sub(r' ?\[N\d+\]','',s).strip()
   items.append(dict(anchor=f'META-{part}-{i}',version=ver,text=s))
for key,n in notes.items():items.append(dict(anchor=key,version='B',text=n))
(p/'models-final-input.json').write_text(json.dumps(items,ensure_ascii=False))
print(len(items))
