from pathlib import Path
import json,zipfile,hashlib,re,html
d=Path('w36-42-global')
l=json.loads((d/'native-batch01-selection.json').read_text());rows={x['id']:x for x in l['selected']}
for side,p in [('old',Path('root-no-deferral/broad-native-pilot.docx')),('new',d/'w36-batch01-pilot-NOT-RELEASE.docx')]:
 expected={k:hashlib.sha256(x['original' if side=='old' else 'after'].encode()).hexdigest() for k,x in rows.items()}
 with zipfile.ZipFile(p) as z:xml=z.read('word/document.xml')
 root=re.search(rb'<w:document\b[^>]*>',xml).group()
 idp=b'|'.join(k.encode() for k in rows);pat=rb'<w:p\b[^>]*w14:paraId="('+idp+rb')"[^>]*>.*?</w:p>'
 matches=list(re.finditer(pat,xml,re.S));assert len(matches)==len(rows)
 for m in matches:
  i=m[1].decode();text=''.join(html.unescape(v.decode()) for v in re.findall(rb'<w:t(?:\s[^>]*)?>(.*?)</w:t>',m.group(),re.S));assert hashlib.sha256(text.encode()).hexdigest()==expected[i]
 with zipfile.ZipFile(d/f'batch01-mini-{side}.docx','w',compression=8) as z:z.writestr('word/document.xml',root+b'<w:body>'+b''.join(m.group() for m in matches)+b'</w:body></w:document>')
