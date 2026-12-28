from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from copy import copy
import argparse,base64,gzip,hashlib,json,re
p=argparse.ArgumentParser();p.add_argument('--base',required=True);p.add_argument('--dir',required=True);p.add_argument('--output',required=True);a=p.parse_args()
src=Path(a.base);D=Path(a.dir);dest=Path(a.output);assert src.resolve()!=dest.resolve() and not dest.exists()
ds=json.loads((D/'derrida-native-fragments.json').read_text());fs=json.loads((D/'fitra-native-fragments.json').read_text());ls=json.loads((D/'current-source-locks.json').read_text());ts=json.loads((D/'fitriyyat-native-fragments-repaired.json').read_text());tls=json.loads((D/'fitriyyat-current-source-locks.json').read_text());ls['locks'].update({k:{'text_sha':v['text_sha'],'raw_sha':v['raw_sha']} for k,v in tls['locks'].items()})
H=lambda b:hashlib.sha256(b).hexdigest()
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';P='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
txt=lambda q:''.join(t.text or '' for t in q.iter(W+'t'))
def get(k,raw):
 m=list(re.finditer(rb'<w:p(?=[ >])[^>]*w14:paraId="'+k.encode()+rb'"[^>]*>.*?</w:p>',raw,re.S));assert len(m)==1,(k,len(m));return m[0]
def decode(x):return gzip.decompress(base64.b64decode(x))
def ids(b):return set(re.findall(rb'w14:paraId="([A-Fa-f0-9]{8})"',b))
def nids(b):return set(re.findall(rb'<w:footnote(?=[ >])[^>]*w:id="(-?[0-9]+)"',b))
def refs(b):return re.findall(rb'<w:footnoteReference(?=[ >])[^>]*w:id="(-?[0-9]+)"',b)
def number_remap(b,mp,tag):
 return re.sub(rb'(<w:'+tag+rb'(?=[ >])[^>]*w:id=")(-?[0-9]+)(")',lambda m:m[1]+mp.get(m[2],m[2])+m[3],b)
def font_headings(b):
 changed=[]
 def onp(m):
  q=m.group()
  if b'<w:pStyle w:val="Heading3"' not in q:return q
  k=re.search(rb'w14:paraId="([A-Fa-f0-9]{8})"',q);assert k
  def f(n):
   val=n.group()
   return re.sub(rb'(w:(?:ascii|hAnsi|cs|eastAsia)=")[^"]+(")',rb'\g<1>Reem Kufi\2',val)
  qq=re.sub(rb'<w:rFonts\b[^>]*/>',f,q);assert b'Reem Kufi' in qq
  changed.append(k[1].decode())
  return qq
 return re.sub(rb'<w:p(?=[ >])[^>]*>.*?</w:p>',onp,b,flags=re.S),changed
with ZipFile(src) as z:
 raw=z.read('word/document.xml');fraw=z.read('word/footnotes.xml');root=E.fromstring(raw);lookup={q.get(P):q for q in root.iter(W+'p') if q.get(P)}
 for k,v in ls['locks'].items():
  assert H(txt(lookup[k]).encode())==v['text_sha'],('source text',k)
  assert H(get(k,raw).group())==v['raw_sha'],('source XML',k)
 for pair,v in ls['gaps'].items():
  a,b=pair.split('-');gap=raw[get(a,raw).end():get(b,raw).start()];assert H(gap)==v['sha'] and len(gap)==v['size'],pair
 dbody,ann,dnotes=[decode(ds[k]) for k in ('body','ann','notes')];fb,fn=[decode(fs[k]) for k in ('body','notes')]
 assert [H(dbody),H(ann),H(dnotes)]==ds['sha'] and [H(fb),H(fn)]==fs['sha']
 tb,tn=[decode(ts[k]) for k in ('body','notes')];tr=ts['relations'].encode();assert [H(tb),H(tn),H(tr)]==ts['sha'];all_new=ids(dbody+ann+dnotes+fb+fn+tb+tn);assert len(all_new)==174+186+112
 assert not all_new&ids(raw+fraw),[x.decode() for x in all_new&ids(raw+fraw)]
 dmap={v:str(8801+i).encode() for i,v in enumerate(sorted(nids(dnotes),key=int))};fmap={v:str(8807+i).encode() for i,v in enumerate(sorted(nids(fn),key=int))};assert len(dmap)==6 and len(fmap)==13
 tmap={v:str(8820+i).encode() for i,v in enumerate(sorted(nids(tn),key=int))};assert len(tmap)==6
 assert not (set(dmap.values())|set(fmap.values())|set(tmap.values()))&nids(fraw)
 db=number_remap(dbody,dmap,b'footnoteReference');an=number_remap(ann,dmap,b'footnoteReference');ft=number_remap(fb,fmap,b'footnoteReference');dfn=number_remap(dnotes,dmap,b'footnote');ffn=number_remap(fn,fmap,b'footnote')
 tt=number_remap(tb,tmap,b'footnoteReference');tfn=number_remap(tn,tmap,b'footnote');assert set(refs(db+an))==nids(dfn) and set(refs(ft))==nids(ffn) and set(refs(tt))==nids(tfn)
 db,dh=font_headings(db);an,ah=font_headings(an);ft,fh=font_headings(ft);tt,th=font_headings(tt)
 # Original text hashes preserved despite notes remap/font change.
 def fragment_read(b):
  rr=E.fromstring(b'<root xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main" xmlns:w14="http://schemas.microsoft.com/office/word/2010/wordml">'+b+b'</root>')
  return {q.get(P):txt(q) for q in rr.iter(W+'p') if q.get(P)}
 assert fragment_read(dbody+ann+dnotes)==fragment_read(db+an+dfn)
 assert fragment_read(fb+fn)==fragment_read(ft+ffn)
 assert fragment_read(tb+tn)==fragment_read(tt+tfn)
 ins=[(get('0073B6D3',raw).start(),ft+tt,'fitra-then-fitriyyat'),(get('00256040',raw).start(),an,'derrida-qabli6'),(get('5CAADBD4',raw).start(),db,'derrida-q10')]
 assert [i[0] for i in ins]==sorted(i[0] for i in ins)
 new=raw
 for pos,frag,name in reversed(ins):new=new[:pos]+frag+new[pos:]
 restored=new
 for pos,frag,name in ins:
  assert restored[pos:pos+len(frag)]==frag
  restored=restored[:pos]+restored[pos+len(frag):]
 assert restored==raw
 fpos=fraw.rindex(b'</w:footnotes>');fadd=dfn+ffn+tfn;newf=fraw[:fpos]+fadd+fraw[fpos:]
 assert newf[:fpos]+newf[fpos+len(fadd):]==fraw
 rr=E.fromstring(new);fr=E.fromstring(newf);current={q.get(P):txt(q) for rootx in (rr,fr) for q in rootx.iter(W+'p') if q.get(P)}
 expected=fragment_read(db+an+dfn+ft+ffn+tt+tfn)
 assert len(expected)==472 and all(current[k]==v for k,v in expected.items())
 # Exact footnotes and body text, native geometry retained. Check new tables width against current 10466dxa.
 tables=[]
 for tbl in rr.iter(W+'tbl'):
  ps=[q.get(P) for q in tbl.iter(W+'p') if q.get(P)]
  if not any(p and p.encode() in all_new for p in ps):continue
  grid=tbl.find(W+'tblGrid');cols=[int(q.get(W+'w')) for q in grid.findall(W+'gridCol')]
  assert sum(cols)<=10466,(ps[0],cols)
  tables.append({'first':ps[0],'last':ps[-1],'rows':len(tbl.findall(W+'tr')),'grid_width':sum(cols),'cols':cols,'rails':len(tbl.findall('.//'+W+'tcBorders/'+W+'right'))})
 assert len(tables)==24 and sum(t['rows'] for t in tables[:7])==len(fs['manifest']['fitch']),(len(tables),sum(t['rows'] for t in tables[:7]))
 relpart='word/_rels/footnotes.xml.rels';oldrel=z.read(relpart);relroot=E.fromstring(oldrel);inrel=E.fromstring(tr);oldids={q.get('Id') for q in relroot};newids={q.get('Id') for q in inrel};assert len(newids)==6 and not oldids&newids
 incoming=b''.join(re.findall(rb'<Relationship(?=[ >])[^>]*/>',tr));assert len(re.findall(rb'<Relationship(?=[ >])[^>]*/>',incoming))==6
 rp=oldrel.rindex(b'</Relationships>');newrel=oldrel[:rp]+incoming+oldrel[rp:];assert newrel[:rp]+newrel[rp+len(incoming):]==oldrel and len(E.fromstring(newrel))==len(relroot)+6
 # Match every new relationship to its actual hyperlink in note body.
 assert set(re.findall(rb'r:id="([^"]+)"',tfn))=={k.encode() for k in newids}
 with ZipFile(dest,'w') as out:
  out.comment=z.comment
  for zi in z.infolist():out.writestr(copy(zi),new if zi.filename=='word/document.xml' else newf if zi.filename=='word/footnotes.xml' else newrel if zi.filename==relpart else z.read(zi.filename))
 with ZipFile(dest) as out:
  assert out.testzip() is None
  assert all(out.read(k)==z.read(k) for k in z.namelist() if k not in ('word/document.xml','word/footnotes.xml',relpart))
  for k in out.namelist():
   if k.endswith(('.xml','.rels')):E.fromstring(out.read(k))
 report={'source_sha':H(src.read_bytes()),'candidate_sha':H(dest.read_bytes()),'source_locks':len(ls['locks']),'source_crosswalk':70,'native_texts':len(expected),'signal_rows':447,'notes':25,'heading3_font_normalized':dh+ah+fh+th,'tables':tables,'notes_remapped':{n.decode():v.decode() for n,v in dmap.items()}|{'fitra:'+n.decode():v.decode() for n,v in fmap.items()}|{'fitriyyat:'+n.decode():v.decode() for n,v in tmap.items()},'relationship_inverse_exact':True,'relationships_added':sorted(newids),'inverse_exact':True,'other_zip_parts_exact':True,'gaps_preserved':ls['gaps'],'insertion_sha':{name:H(frag) for pos,frag,name in ins},'note_insertion_sha':H(fadd),'relationship_insertion_sha':H(incoming),'fitriyyat_repair_rows':len(ts['changes']),'fitriyyat_note81_source_repaired':True,'primary_sources_and_models':'exact reconstructed prior V3+refined Fitra text hashes, model rerun/visual root required'}
 Path(str(dest)+'.report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2));Path(str(dest)+'.models.json').write_text(json.dumps([{'anchor':k,'version':'rebased-final','text':v} for k,v in expected.items()],ensure_ascii=False))
 print(json.dumps(report,ensure_ascii=False))
