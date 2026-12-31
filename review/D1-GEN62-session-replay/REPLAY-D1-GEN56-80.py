#!/usr/bin/env python3
# Exact complete native D1 chain through GEN80; no external source other than authenticated D2 GEN55 Word.
import argparse,base64,copy,hashlib,json,pathlib,tempfile,zipfile,shutil
p=argparse.ArgumentParser();p.add_argument('base');p.add_argument('output');a=p.parse_args()
R=pathlib.Path(__file__).resolve().parent;H=lambda x:hashlib.sha256(x).hexdigest();C=json.loads((R/'CHAIN-GEN80.json').read_text())
src=pathlib.Path(a.base);out=pathlib.Path(a.output);assert not out.exists() and H(src.read_bytes())==C['base_D2_GEN55_sha256']
with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
 tmp=pathlib.Path(tmp)
 for n,row in enumerate(C['stages']):
  b=(R/row['receipt']).read_bytes();assert H(b)==row['sha256'];rec=json.loads(b)
  dst=tmp/f'gen{n}.docx'
  with zipfile.ZipFile(src) as z:
   parts={op.get('part','word/document.xml') for op in rec['native_ops']};raws={k:z.read(k) for k in parts}
   for op in rec['native_ops']:
    if 'before_raw_b64' in op:x,y=map(base64.b64decode,[op['before_raw_b64'],op['after_raw_b64']]);assert H(x)==op['before_raw_sha256'] and H(y)==op['after_raw_sha256']
    else:x,y=map(base64.b64decode,[op['raw_before_b64'],op['raw_after_b64']]);assert H(x)==op['raw_before_sha256'] and H(y)==op['raw_after_sha256']
    part=op.get('part','word/document.xml');assert raws[part].count(x)==1;raws[part]=raws[part].replace(x,y,1)
   with zipfile.ZipFile(dst,'w') as zz:
    if n==0:
     bb=(R/'GEN56-assets.json').read_bytes();assert H(bb)==C['assets_sha256'];assets=json.loads(bb)
     rel=base64.b64decode(assets['relationships_after_b64']);assert H(rel)==assets['relationships_after_sha256']
     zz.comment=z.comment
    for i in z.infolist():zz.writestr(copy.copy(i),raws[i.filename] if i.filename in raws else rel if n==0 and i.filename=='word/_rels/document.xml.rels' else z.read(i.filename))
    if n==0:
     for name,val in assets['media'].items():
      info=zipfile.ZipInfo(name,tuple(val['zipinfo']['date_time']))
      for key,value in val['zipinfo'].items():
       if key!='date_time':setattr(info,key,value)
      info.extra=base64.b64decode(val['extra_b64']);info.comment=base64.b64decode(val['comment_b64'])
      data=base64.b64decode(val['data_b64']);assert H(data)==val['sha256'];zz.writestr(info,data)
  assert H(dst.read_bytes())==row['after_word_sha256'],(row['generation'],H(dst.read_bytes()))
  print('GEN',row['generation'],row['after_word_sha256'],flush=True);src=dst
 assert H(src.read_bytes())==C['final_GEN80_sha256']
 shutil.copyfile(src,out)
