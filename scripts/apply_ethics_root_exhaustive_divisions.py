#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
from copy import copy
import argparse,hashlib,json

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
PID=W14+'paraId'
SIDES=('top','left','bottom','right','insideH','insideV')
OUTER='EthicsRootExhaustiveDivision'
CONNECTOR='EthicsRootDivisionConnector'
BRANCHES='EthicsRootDivisionBranches'

SPECS=[
 {'connection':47,'warrant_pids':['270BF31E'],'split_pid':'270BF31E','branch1_pids':['63006FD4'],'branch2_pids':['2A4A08B5'],'common_pid':'3770E2A9','basis':'الحكم اللاحق إما يحقق ت٤ أو لا يحققه'},
 {'connection':47,'warrant_pids':['63120E6A'],'split_pid':'63120E6A','branch1_pids':['61CD04B8'],'branch2_pids':['624C06B1'],'common_pid':'2482C3DE','basis':'الزيادة الحكمية إما يثبت لها ت٢ أو لا يثبت لها ت٢'},
 {'connection':48,'warrant_pids':['1BFA2DA9'],'split_pid':'1BFA2DA9','branch1_pids':['10CF0DB2'],'branch2_pids':['42F90264'],'common_pid':'303C776D','basis':'الطريق الحسي إما يحقق ت٢ أو لا يحققه'},
 {'connection':49,'warrant_pids':['6E3E7C2F'],'split_pid':'6E3E7C2F','branch1_pids':['5BFF84D4'],'branch2_pids':['0CF48B11'],'common_pid':'57BFB573','basis':'الطريق الفعلي إما يستعمل مقدمة وسيطة أو لا يستعملها'},
 {'connection':49,'warrant_pids':['4B86E51A'],'split_pid':'4B86E51A','branch1_pids':['48E89625'],'branch2_pids':['67175E03','452747FB','329EB6F0','3B67A01B'],'common_pid':'3388AF47','basis':'الطريق المتوسط إما تتحقق ت٣ في كل مقدماته العاملة أو لا تتحقق في كلها'},
 {'connection':52,'warrant_pids':['3B177EDE','3E8AF2DD','7FBFF498'],'split_pid':'7FBFF498','branch1_pids':['691EDD11'],'branch2_pids':['00269998'],'common_pid':'0C08F308','basis':'كل اشتقاق للوجوب يكشف جسرا معياريا إما في مقدمة غير محايدة أو في قاعدة كاسرة'},
 {'connection':53,'warrant_pids':['5EB2EB33','38A09B28'],'split_pid':'38A09B28','branch1_pids':['07DB8B62'],'branch2_pids':['508809EC'],'common_pid':'74A1006C','basis':'كل تحويل للحزمة الأداتية إلى الوجوب يحتاج كسر مقدمة أو كسر قاعدة'},
]
EXPECTED_BY_CONNECTION={45:0,46:0,47:2,48:1,49:2,50:0,51:0,52:1,53:1,54:0}
MISSING_REQUESTED=[55]

def sub(p,n,**a):return E.SubElement(p,W+n,{W+k:str(v) for k,v in a.items()})
def txt(x):return ''.join((n.text or '') for n in x.iter() if n.tag in (W+'t',M+'t'))
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption');return x.get(W+'val','') if x is not None else ''
def ensure(x,n):
 e=x.find(W+n)
 if e is None:e=sub(x,n)
 return e
def borders(tc,active=(),color='555555',sz=5):
 pr=ensure(tc,'tcPr');old=pr.find(W+'tcBorders')
 if old is not None:pr.remove(old)
 b=sub(pr,'tcBorders')
 for side in SIDES:
  e=sub(b,side,val='single' if side in active else 'nil')
  if side in active:
   e.set(W+'sz',str(sz));e.set(W+'color',color);e.set(W+'space','0')
def width_cell(tc,w,span=None):
 pr=ensure(tc,'tcPr');x=pr.find(W+'tcW')
 if x is None:x=sub(pr,'tcW')
 x.set(W+'w',str(int(w)));x.set(W+'type','dxa')
 gs=pr.find(W+'gridSpan')
 if span and span>1:
  if gs is None:gs=sub(pr,'gridSpan')
  gs.set(W+'val',str(span))
 elif gs is not None:pr.remove(gs)
def tiny_p(tc,h=8):
 p=sub(tc,'p');pr=sub(p,'pPr');sub(pr,'spacing',before=0,after=0,line=h,lineRule='exact');sub(pr,'bidi',val=1);sub(pr,'jc',val='center')
 r=sub(p,'r');rp=sub(r,'rPr');sub(rp,'sz',val=2);sub(rp,'szCs',val=2);sub(rp,'rtl',val=1);sub(r,'t').text=''
def table(width,cols,caption=None,bidi=False):
 t=E.Element(W+'tbl');pr=sub(t,'tblPr')
 if bidi:sub(pr,'bidiVisual',val=1)
 sub(pr,'tblW',w=width,type='dxa');sub(pr,'jc',val='center');sub(pr,'tblCellSpacing',w=0,type='dxa');sub(pr,'tblInd',w=0,type='dxa')
 b=sub(pr,'tblBorders')
 for s in SIDES:sub(b,s,val='nil')
 sub(pr,'tblLayout',type='fixed');m=sub(pr,'tblCellMar')
 for s in ('top','left','bottom','right'):sub(m,s,w=0,type='dxa')
 sub(pr,'tblLook',val='0000',firstRow=0,lastRow=0,firstColumn=0,lastColumn=0,noHBand=1,noVBand=1)
 if caption:sub(pr,'tblCaption',val=caption)
 g=sub(t,'tblGrid')
 for ww in cols:sub(g,'gridCol',w=int(ww))
 return t
def connector(width,top=True):
 q=width//4;cols=[q,q,q,width-3*q];t=table(width,cols,CONNECTOR)
 configs=[('trunk',180),('split',180)] if top else [('merge',180),('trunk',180)]
 for kind,h in configs:
  tr=sub(t,'tr');rp=sub(tr,'trPr');sub(rp,'trHeight',val=h,hRule='exact');sub(rp,'cantSplit')
  for i,w in enumerate(cols):
   tc=sub(tr,'tc');width_cell(tc,w);active=set()
   if kind=='trunk' and i==1:active.add('right')
   if kind=='split':
    if i in (1,2):active.add('top')
    if i in (0,2):active.add('right')
   if kind=='merge':
    if i in (1,2):active.add('bottom')
    if i in (0,2):active.add('right')
   borders(tc,active);tiny_p(tc)
 return t
def division_block(width,b1,b2):
 outer=table(width,[width],OUTER)
 tr=sub(outer,'tr');rp=sub(tr,'trPr');sub(rp,'cantSplit')
 tc=sub(tr,'tc');width_cell(tc,width);borders(tc)
 tc.append(connector(width,True))
 half=width//2;bt=table(width,[half,width-half],BRANCHES,bidi=True);br=sub(bt,'tr');brp=sub(br,'trPr');sub(brp,'cantSplit')
 for ps,w in zip((b1,b2),(half,width-half)):
  c=sub(br,'tc');width_cell(c,w);borders(c)
  for p in ps:c.append(p)
 tc.append(bt);tc.append(connector(width,False));tiny_p(tc)
 return outer
def signature(root):
 return [(p.get(PID),txt(p)) for p in root.iter(W+'p') if p.get(PID) or txt(p)]
def text_width(root):
 sec=root.find(W+'body/'+W+'sectPr');sz=sec.find(W+'pgSz');mar=sec.find(W+'pgMar')
 return int(sz.get(W+'w'))-int(mar.get(W+'left'))-int(mar.get(W+'right'))
def direct(body,pid):
 for ch in body:
  if ch.tag==W+'p' and ch.get(PID)==pid:return ch
 raise AssertionError(('missing direct paragraph',pid))
def strip_existing(root):
 body=root.find(W+'body');removed=0
 for outer in list(body.findall(W+'tbl')):
  if cap(outer)!=OUTER:continue
  bt=next((t for t in outer.iter(W+'tbl') if cap(t)==BRANCHES),None);assert bt is not None
  tr=bt.find(W+'tr');cells=tr.findall(W+'tc') if tr is not None else [];assert len(cells)==2
  restored=[]
  for c in cells:
   restored.extend([p for p in c.findall(W+'p') if p.get(PID)])
  idx=body.index(outer);body.remove(outer)
  for off,p in enumerate(restored):body.insert(idx+off,p)
  removed+=1
 assert removed in (0,len(SPECS)),removed
 return removed
def main():
 ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
 with ZipFile(a.input) as z:
  root=E.fromstring(z.read('word/document.xml'),E.XMLParser(remove_blank_text=False,huge_tree=True))
  before=signature(root);removed=strip_existing(root);body=root.find(W+'body');width=text_width(root);records=[]
  for s in SPECS:
   split=direct(body,s['split_pid']);common=direct(body,s['common_pid'])
   b1=[direct(body,pid) for pid in s['branch1_pids']];b2=[direct(body,pid) for pid in s['branch2_pids']]
   ordered=[split]+b1+b2+[common];indices=[list(body).index(x) for x in ordered];assert indices==sorted(indices),(s['connection'],indices)
   warrant_texts=[txt(direct(body,pid)) for pid in s['warrant_pids']]
   for p in b1+b2:body.remove(p)
   body.insert(list(body).index(split)+1,division_block(width,b1,b2))
   records.append({**s,'warrant_texts':warrant_texts,'branch1_first_text':txt(b1[0]),'branch2_first_text':txt(b2[0]),'common_text':txt(common),'max_branch_paragraphs':max(len(b1),len(b2))})
  after=signature(root);assert after==before
  root_count=sum(1 for t in root.iter(W+'tbl') if cap(t)==OUTER);assert root_count==len(SPECS)
  branch_count=sum(1 for t in root.iter(W+'tbl') if cap(t)==BRANCHES);assert branch_count==len(SPECS)
  connector_count=sum(1 for t in root.iter(W+'tbl') if cap(t)==CONNECTOR);assert connector_count==2*len(SPECS)
  xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
  with ZipFile(a.output,'w') as out:
   out.comment=z.comment
   for info in z.infolist():out.writestr(copy(info),xml if info.filename=='word/document.xml' else z.read(info.filename))
 with ZipFile(a.output) as z:assert z.testzip() is None
 per={str(n):sum(x['connection']==n for x in records) for n in range(45,55)}
 assert {int(k):v for k,v in per.items()}==EXPECTED_BY_CONNECTION
 report={'status':'applied_verified_ethics_root_exhaustive_divisions','range':'visible Word connections 45 through 55','boundary_source':'actual Word Heading3 connection titles and fixed paragraph anchors','requested_connections':list(range(45,56)),'present_connections':list(range(45,55)),'missing_requested_connections':MISSING_REQUESTED,'root_division_count':len(records),'expected_by_connection':EXPECTED_BY_CONNECTION,'existing_root_divisions_stripped':removed,'visible_text_and_paraids_preserved':True,'root_captions':{'outer':OUTER,'connector':CONNECTOR,'branches':BRANCHES},'records':records,'input_sha256':hashlib.sha256(a.input.read_bytes()).hexdigest(),'output_sha256':hashlib.sha256(a.output.read_bytes()).hexdigest()}
 a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
 print(json.dumps({k:v for k,v in report.items() if k!='records'},ensure_ascii=False))
if __name__=='__main__':main()
