"""Apply reviewed text-only replacements to actual latest Word; fail closed; no regeneration."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from xml.parsers import expat
from xml.sax.saxutils import escape
from dataclasses import dataclass,field
from hashlib import sha256
import argparse,json,re,copy
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';P='{http://schemas.microsoft.com/office/word/2010/wordml}';M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
sha=lambda x:sha256(x.encode('utf-8') if isinstance(x,str) else x).hexdigest()
@dataclass
class Span:
 start:int; end:int=0; texts:list=field(default_factory=list)
def spans(xml,wanted):
 p=expat.ParserCreate(namespace_separator=' '); stacks=[]; paragraphs=[]; records={}
 def open_(tag,a):
  off=p.CurrentByteIndex;stacks.append((tag,off))
  if tag==W[1:-1]+' p':
   native=a.get(P[1:-1]+' paraId');paragraphs.append(native)
   if native in wanted:
    if native in records:raise ValueError('duplicate paraId '+native)
    records[native]=Span(off)
 def close(tag):
  _,off=stacks.pop();end=p.CurrentByteIndex
  if tag==W[1:-1]+' p':
   native=paragraphs.pop()
   if native in wanted:
    if not xml.startswith(b'</w:p>',end):raise ValueError('nonstandard paragraph close '+native)
    records[native].end=end+6
  elif tag==W[1:-1]+' t' and paragraphs and paragraphs[-1] in wanted:
   start_tag_end=xml.index(b'>',off)+1
   if xml[start_tag_end-2:start_tag_end]==b'/>' or start_tag_end==end:return
   if not xml.startswith(b'</w:t>',end):raise ValueError('nonstandard text close')
   records[paragraphs[-1]].texts.append((off,start_tag_end,end))
 p.StartElementHandler=open_;p.EndElementHandler=close;p.Parse(xml,True);return records
def text(p):return ''.join(x.text or '' for x in p.iter(W+'t'))
def nodehash(p):return sha(E.tostring(p,method='c14n',with_comments=True))
def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('patch',type=Path);ap.add_argument('output',type=Path);ap.add_argument('report',type=Path);a=ap.parse_args();assert a.word.resolve()!=a.output.resolve()
 manifest=json.loads(a.patch.read_text()); edits=manifest['replacements']; ids={r['paraId'] for r in edits}; assert len(ids)==len(edits)
 allowed=set(manifest['allowed_paraIds']);assert ids<=allowed
 with ZipFile(a.word) as z:
  xml=z.read('word/document.xml'); doc=E.fromstring(xml); rows={}; dup=set()
  for p in doc.iter(W+'p'):
   id=p.get(P+'paraId');
   if id:
    if id in rows:dup.add(id)
    rows[id]=p
  assert not (ids & dup); ranges=spans(xml,ids); changes=[]; accepted=[]; excluded=[]
  for r in edits:
   id=r['paraId']; p=rows.get(id)
   try:
    assert p is not None and id in ranges,'missing native anchor'
    assert r['before']!=r['after'] and sha(r['before'])==r['before_sha256'] and sha(r['after'])==r['after_sha256'],'incorrect patch checksum'
    assert text(p)==r['before'] and sha(text(p))==r['before_sha256'],'before text mismatch'
    assert nodehash(p)==r['before_xml_sha256'],'before XML mismatch'
    assert not list(p.iter(M+'oMath')) and not list(p.iter(W+'footnoteReference')),'contains equation or footnote'
    assert all(c.tag in [W+'pPr',W+'r',W+'bookmarkStart',W+'bookmarkEnd'] for c in p),'nonplain structure'
    ts=[t for t in p.iter(W+'t') if t.text]; assert ts and len(ts)==len(ranges[id].texts),'no text spans'
    props={nodehash(t.getparent().find(W+'rPr')) if t.getparent().find(W+'rPr') is not None else '' for t in ts}
    assert len(props)==1,'mixed run formatting'
    assert all(c.tag in [W+'rPr',W+'t'] for t in ts for c in t.getparent()),'nontext run content'
    s=ranges[id]
    for j,(off,st,en) in enumerate(s.texts):
     if j==0:
      v=r['after'];opening=xml[off:st]
      if v!=v.strip() and b'xml:space=' not in opening:opening=opening[:-1]+b' xml:space="preserve">'
      changes.append((off,en,opening+escape(v).encode()))
     else:changes.append((st,en,b''))
    accepted.append(id)
   except (AssertionError,ValueError) as ex:excluded.append({'paraId':id,'reason':str(ex)})
  out=[];pos=0
  for st,en,b in sorted(changes):assert st>=pos;out.extend((xml[pos:st],b));pos=en
  out.append(xml[pos:]); revised=b''.join(out); new=E.fromstring(revised)
  oldps=list(doc.iter(W+'p'));newps=list(new.iter(W+'p'));assert len(oldps)==len(newps)
  for p,q in zip(oldps,newps):
   id=p.get(P+'paraId');assert id==q.get(P+'paraId')
   if id not in accepted:assert nodehash(p)==nodehash(q),'outside edit changed'
   else:assert text(q)==next(x['after'] for x in edits if x['paraId']==id)
  with ZipFile(a.output,'w') as outzip:
   outzip.comment=z.comment
   for f in z.infolist():outzip.writestr(copy.copy(f),revised if f.filename=='word/document.xml' else z.read(f))
  with ZipFile(a.output) as o:
   assert o.testzip() is None
   assert o.namelist()==z.namelist()
   assert all(o.read(name)==z.read(name) for name in z.namelist() if name!='word/document.xml')
 a.report.write_text(json.dumps({'input_docx_sha256':sha(a.word.read_bytes()),'output_docx_sha256':sha(a.output.read_bytes()),'accepted':accepted,'excluded':excluded,'nonedited_paragraphs_preserved':True,'other_package_parts_identical':True},indent=1)); print('accepted',len(accepted),'excluded',len(excluded))
if __name__=='__main__':main()
