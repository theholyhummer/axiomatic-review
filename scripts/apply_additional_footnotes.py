#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from copy import copy
import json,re
from xml.etree import ElementTree as ET
from apply_verified_edits import source_paragraphs
from apply_arabic_layout import NOTE_PR,note_ref,ref,tx,RUN

ROOT=Path(__file__).resolve().parents[1]
MANIFEST=ROOT/'review/additional-footnotes.json'
DOC='word/document.xml';FN='word/footnotes.xml'
WURI='http://schemas.openxmlformats.org/wordprocessingml/2006/main'
W14URI='http://schemas.microsoft.com/office/word/2010/wordml'
W='{'+WURI+'}';W14='{'+W14URI+'}'
ET.register_namespace('w',WURI);ET.register_namespace('w14',W14URI)

def plain(p):return ''.join(t.text or '' for t in p.iter(W+'t'))

def splice(raw,changes):
 out=[];end=0
 for a,b,data in sorted(changes,key=lambda x:x[0]):
  assert a>=end
  out.extend((raw[end:a],data));end=b
 return b''.join([*out,raw[end:]])

def make_note(nid,npid,text):
 xml=(f'<w:footnote xmlns:w="{WURI}" xmlns:w14="{W14URI}" w:id="{nid}">'
      f'<w:p w14:paraId="{npid}" w14:textId="77777777">'+NOTE_PR+
      note_ref().decode()+tx(text,12)+'</w:p></w:footnote>')
 return ET.fromstring(xml)

def patch(path):
 path=Path(path)
 data=json.loads(MANIFEST.read_text(encoding='utf-8'))['notes']
 active=[n for n in data if n.get('enabled',True)]
 anchors={n['anchor'] for n in active}
 with ZipFile(path) as z:
  old=z.read(DOC);oldfn=z.read(FN)
 fnroot=ET.fromstring(oldfn)
 existing={}
 for note in fnroot.findall(W+'footnote'):
  nid=int(note.get(W+'id'))
  if nid<=0:continue
  for p in note.iter(W+'p'):
   pid=p.get(W14+'paraId')
   if pid and pid.startswith('76E03'):
    existing[pid]=(nid,note)
 removed_ids=set();removed=0
 for i,n in enumerate(data):
  if n.get('enabled',True):continue
  npid=f'{0x76E03000+i:08X}'
  if npid in existing:
   nid,note=existing.pop(npid)
   removed_ids.add(nid);fnroot.remove(note);removed+=1
 stale_refs_removed=0
 if removed_ids:
  def strip_disabled_ref(m):
   nonlocal stale_refs_removed
   hit=re.search(rb'<w:footnoteReference\\b[^>]*w:id="(-?\\d+)"[^>]*/>',m[0])
   if hit is not None and int(hit.group(1)) in removed_ids:
    stale_refs_removed+=1
    return b''
   return m[0]
  old=RUN.sub(strip_disabled_ref,old)
 root=ET.fromstring(old)
 byid={p.get(W14+'paraId'):p for p in root.iter(W+'p') if p.get(W14+'paraId')}
 assert anchors<=set(byid),anchors-set(byid)
 loc=source_paragraphs(old,anchors)
 used={int(n.get(W+'id')) for n in fnroot.findall(W+'footnote')}
 nextid=max(used)+1
 dc=[];added=updated=reattached=0;records=[];updated_ids=set()
 for i,n in enumerate(data):
  pid=n['anchor'];npid=f'{0x76E03000+i:08X}'
  if not n.get('enabled',True):
   records.append({'anchor':pid,'section':n['section'],'status':'disabled'})
   continue
  if npid in existing:
   nid,note=existing[npid]
   refs=[x for x in byid[pid].iter(W+'footnoteReference') if int(x.get(W+'id'))==nid]
   if len(refs)==0:
    assert not list(byid[pid].iter(W+'footnoteReference')),(pid,nid,'anchor has another footnote')
    pos=loc[pid].stop-len(b'</w:p>')
    dc.append((pos,pos,ref(nid)));reattached+=1
   else:
    assert len(refs)==1,(pid,nid,'duplicate existing reference')
   if plain(note).strip()!=n['text']:
    children=list(fnroot);idx=children.index(note)
    fresh=make_note(nid,npid,n['text'])
    fnroot.remove(note);fnroot.insert(idx,fresh)
    existing[npid]=(nid,fresh)
    updated_ids.add(nid);updated+=1
    records.append({'anchor':pid,'note_id':nid,'section':n['section'],'status':'updated'})
   else:
    records.append({'anchor':pid,'note_id':nid,'section':n['section'],'status':'existing'})
   continue
  assert not list(byid[pid].iter(W+'footnoteReference')),(pid,'anchor already has another footnote')
  nid=nextid;nextid+=1
  pos=loc[pid].stop-len(b'</w:p>')
  dc.append((pos,pos,ref(nid)))
  fresh=make_note(nid,npid,n['text'])
  fnroot.append(fresh);existing[npid]=(nid,fresh)
  added+=1
  records.append({'anchor':pid,'note_id':nid,'section':n['section'],'status':'added'})
 new=splice(old,dc)
 newfn=ET.tostring(fnroot,encoding='utf-8',xml_declaration=True)
 nr=ET.fromstring(new);fr=ET.fromstring(newfn)
 nb={p.get(W14+'paraId'):p for p in nr.iter(W+'p') if p.get(W14+'paraId')}
 notes={int(n.get(W+'id')):n for n in fr.findall(W+'footnote') if int(n.get(W+'id'))>0}
 for rec,n in zip(records,data):
  if not n.get('enabled',True):
   continue
  nid=rec['note_id']
  assert plain(notes[nid]).strip()==n['text'],(n['anchor'],nid)
  assert len([x for x in nb[n['anchor']].iter(W+'footnoteReference') if int(x.get(W+'id'))==nid])==1
  assert len(list(notes[nid].iter(W+'footnoteRef')))==1
 assert {k:plain(v) for k,v in byid.items()}=={k:plain(v) for k,v in nb.items()}
 for on in ET.fromstring(oldfn).findall(W+'footnote'):
  oid=int(on.get(W+'id'))
  if oid>0 and oid not in updated_ids and oid not in removed_ids:
   assert plain(on).strip()==plain(notes[oid]).strip(),oid
 refs=[int(x.get(W+'id')) for x in nr.iter(W+'footnoteReference')]
 ids={int(x.get(W+'id')) for x in fr.findall(W+'footnote') if int(x.get(W+'id'))>0}
 assert set(refs)==ids and len(refs)==len(set(refs)),('footnote/reference mismatch',sorted(ids-set(refs)),sorted(set(refs)-ids))
 if dc or added or updated or removed or stale_refs_removed:
  tmp=path.with_suffix('.additional-footnotes.tmp')
  with ZipFile(path) as zin,ZipFile(tmp,'w') as zout:
   zout.comment=zin.comment
   for item in zin.infolist():
    zout.writestr(copy(item),new if item.filename==DOC else newfn if item.filename==FN else zin.read(item.filename))
  with ZipFile(path) as a,ZipFile(tmp) as z:
   assert z.testzip() is None and a.namelist()==z.namelist()
   assert all(a.read(k)==z.read(k) for k in a.namelist() if k not in (DOC,FN))
  tmp.replace(path)
 report={'requested':len(active),'configured':len(data),'disabled':len(data)-len(active),'added':added,'updated':updated,
         'removed_disabled_definitions':removed,'removed_disabled_references':stale_refs_removed,
         'introduction':sum(n['section']=='intro' for n in active),
         'preliminaries':sum(n['section']=='preliminaries' for n in active),
         'reattached':reattached,'records':records}
 (ROOT/'review/additional-footnotes-verification.json').write_text(
  json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
 print('Verified additional native footnotes:',len(active),'requested;',len(data)-len(active),'disabled;',added,'added;',updated,'updated;',removed,'disabled definitions removed;',stale_refs_removed,'disabled references removed;',reattached,'reattached.')

if __name__=='__main__':
 import sys
 patch(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'edits/r2-reviewed.docx')
