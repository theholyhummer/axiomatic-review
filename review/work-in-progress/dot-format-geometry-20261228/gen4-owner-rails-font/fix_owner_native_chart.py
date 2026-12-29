#!/usr/bin/env python3
"""Repair the two actual editable Qabli chart hosts, with legend alongside and note centered below the plot.
Native chart parts and data, all text/IDs/notes, outside raw spans and every other package member are preserved exactly."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import sys,hashlib,copy,json,re
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';WP='{http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing}';C='{http://schemas.openxmlformats.org/drawingml/2006/chart}';R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}';I='{http://schemas.microsoft.com/office/word/2010/wordml}paraId';H=lambda b:hashlib.sha256(b).hexdigest();src,out=map(Path,sys.argv[1:3]);expected={'charts/qabli-zero-1.xml':'7AF70021','charts/qabli-zero-2.xml':'7AF70020'}
def getset(p,k,attrs):
 c=p.find(W+k)
 if c is None:c=E.SubElement(p,W+k)
 for a,v in attrs.items():c.set(W+a,str(v))
 return c
def semantic(p):
 return [(E.QName(e).localname,e.text or '',tuple(sorted(e.attrib.items()))) for e in p.iter() if isinstance(e.tag,str) and E.QName(e).localname in ['t','tab','br','footnoteReference','bookmarkStart','bookmarkEnd','instrText','fldChar','chart','extent']]
with ZipFile(src) as z:
 raw=z.read('word/document.xml'); rel=E.fromstring(z.read('word/_rels/document.xml.rels')); chartids={e.get('Id'):e.get('Target') for e in rel if e.get('Target') in expected};assert len(chartids)==2
 start=re.search(rb'<(?:w|ns0):document(?=[\s>])[^>]*>',raw).start();end=re.search(rb'<(?:w|ns0):body(?=[\s>])[^>]*>',raw).start();rootopen=raw[start:end]; close=b'</w:body></w:document>' # this corpus uses w prefix
 stack=[];ranges=[]
 for m in re.finditer(rb'<w:tbl(?=[\s>])[^>]*>|</w:tbl>',raw):
  if m[0].startswith(b'</'):s=stack.pop();ranges.append((s,m.end()))
  else:stack.append(m.start())
 ops=[];reports=[]
 for rid,target in chartids.items():
  m=re.search(rb'<(?:c|ns\d+):chart\b[^>]*(?:r|ns\d+):id="'+rid.encode()+rb'"[^>]*/>',raw);assert m,(rid,'chart missing');s,e=min([(s,e) for s,e in ranges if s<m.start()<e],key=lambda t:t[1]-t[0]);old=raw[s:e]
  wrap=E.fromstring(rootopen+b'<w:body>'+old+close); t=wrap.find(W+'body')[0];before=semantic(t);row=t.find(W+'tr');cells=row.findall(W+'tc');assert len(cells)==3 and len(t.findall(W+'tr'))==1
  chart=next(c for c in t.iter(C+'chart') if c.get(R+'id')==rid);cell=next(chart.iterancestors(W+'tc'));assert cell is cells[1] and len(list(cells[0].iter(W+'tbl')))==1 and not ''.join(v.text or '' for v in cells[2].iter(W+'t')).strip()
  inline=next(chart.iterancestors(WP+'inline'));ext=inline.find(WP+'extent');cw=int(ext.get('cx'))//635;ch=int(ext.get('cy'))//635;assert cw<=5900 and cw>=5800,(rid,cw)
  grid=t.find(W+'tblGrid');oldwidth=[int(c.get(W+'w')) for c in grid];assert len(oldwidth)==3;newwidth=[1800,5900,66];assert sum(newwidth)==7766;getset(t.find(W+'tblPr'),'tblW',{'w':7766,'type':'dxa'})
  for g,c,w in zip(grid,cells,newwidth):g.set(W+'w',str(w));getset(c.find(W+'tcPr'),'tcW',{'w':w,'type':'dxa'})
  # Like the reference side-table layout: top-aligned non-overlapping legend, enough native width.
  for c in cells[:2]:getset(c.find(W+'tcPr'),'vAlign',{'val':'top'})
  nested=next(cells[0].iter(W+'tbl'));getset(nested.find(W+'tblPr'),'tblW',{'w':1740,'type':'dxa'});ng=nested.find(W+'tblGrid');assert len(ng)==2
  for g,w in zip(ng,[660,1080]):g.set(W+'w',str(w))
  for tr in nested.findall(W+'tr'):
   for c,w in zip(tr.findall(W+'tc'),[660,1080]):getset(c.find(W+'tcPr'),'tcW',{'w':w,'type':'dxa'})
  # Critical: an inline drawing must be allowed its full native height, not inherit exact body-line height.
  p=next(chart.iterancestors(W+'p'));pp=p.find(W+'pPr');getset(pp,'spacing',{'before':0,'after':20,'line':ch+80,'lineRule':'atLeast'});getset(pp,'ind',{'left':0,'right':0,'firstLine':0});getset(pp,'jc',{'val':'center'});getset(pp,'keepNext',{'val':1});getset(pp,'keepLines',{'val':1})
  getset(row.find(W+'trPr'),'cantSplit',{'val':1})
  assert semantic(t)==before,(rid,'native content changed');new=E.tostring(t,encoding='UTF-8');ops.append((s,e,old,new,rid))
  # Align the existing note beneath the diagram column without moving it or changing its text or ID.
  noteid=expected[target];key=b':paraId="'+noteid.encode()+b'"';assert raw.count(key)==1,noteid; k=raw.index(key);ns=raw.rfind(b'<',0,k);ne=raw.index(b'</w:p>',k)+len(b'</w:p>');oldn=raw[ns:ne];assert ns>=e
  nw=E.fromstring(rootopen+b'<w:body>'+oldn+close);np=nw.find(W+'body')[0];nsem=semantic(np);assert np.get(I)==noteid;pp=np.find(W+'pPr');getset(pp,'ind',{'left':1800,'right':66,'firstLine':0});getset(pp,'jc',{'val':'center'});getset(pp,'spacing',{'before':60,'after':120,'line':300,'lineRule':'atLeast'});assert semantic(np)==nsem;newn=E.tostring(np,encoding='UTF-8');ops.append((ns,ne,oldn,newn,noteid));reports.append({'chart':target,'relationship':rid,'old_cols':oldwidth,'new_cols':newwidth,'chart_width_twips':cw,'chart_height_twips':ch,'chart_paragraph_minimum':ch+80,'note_aligned_to_chart':noteid,'native_chart_data_and_semantic_events_exact':True})
 ops.sort();parts=[];pos=0
 for s,e,o,n,_ in ops:assert s>=pos;parts.extend((raw[pos:s],n));pos=e
 parts.append(raw[pos:]);xml=b''.join(parts);inverse=xml
 for s,e,o,n,i in reversed(ops):assert inverse.count(n)==1,(i,'inverse');inverse=inverse.replace(n,o,1)
 assert inverse==raw
 # Stream-parse validity, without duplicating whole DOM.
 import xml.parsers.expat as expat
 expat.ParserCreate(namespace_separator='|').Parse(xml,True)
 with ZipFile(out,'w') as w:
  for info in z.infolist():w.writestr(copy.copy(info),xml if info.filename=='word/document.xml' else z.read(info.filename))
 with ZipFile(out) as w:assert all(w.read(n)==z.read(n) for n in z.namelist() if n!='word/document.xml')
rep={'source_sha':H(src.read_bytes()),'candidate_sha':H(out.read_bytes()),'records':reports,'inverse_exact':True,'other_zip_parts_exact':True};out.with_suffix('.owner-chart.json').write_text(json.dumps(rep,ensure_ascii=False,indent=2));print(json.dumps(rep,ensure_ascii=False))
