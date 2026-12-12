#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
import argparse,json,re,hashlib

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
PID=W14+'paraId'
DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')
OUTER='EthicsRootExhaustiveDivision';CONNECTOR='EthicsRootDivisionConnector';BRANCHES='EthicsRootDivisionBranches'
EXPECTED_ROOT={45:0,46:0,47:2,48:1,49:2,50:0,51:0,52:1,53:1,54:0}
EXPECTED_CONTINUATION={45:2,46:1,47:0,48:0,49:0,50:0,51:0,52:0,53:0,54:0}
EXPECTED=[
 {'connection':47,'split_pid':'270BF31E','branch1_pids':['63006FD4'],'branch2_pids':['2A4A08B5'],'common_pid':'3770E2A9','split_snippet':'الحكم اللاحق اما يحقق ت٤ او لا يحققه','common_snippet':'تستوعب القسمة الاولى'},
 {'connection':47,'split_pid':'63120E6A','branch1_pids':['61CD04B8'],'branch2_pids':['624C06B1'],'common_pid':'2482C3DE','split_snippet':'الزيادة الحكمية اما يثبت لها ت٢ او لا يثبت لها ت٢','common_snippet':'تستوعب القسمة الثانية'},
 {'connection':48,'split_pid':'1BFA2DA9','branch1_pids':['10CF0DB2'],'branch2_pids':['42F90264'],'common_pid':'303C776D','split_snippet':'كل طريق يستعمل الحس في اثبات ت٥ اما يحقق ت٢ او لا يحققه','common_snippet':'تنحصر طرق التقوية'},
 {'connection':49,'split_pid':'6E3E7C2F','branch1_pids':['5BFF84D4'],'branch2_pids':['0CF48B11'],'common_pid':'57BFB573','split_snippet':'كل طريق فعلي اما يستعمل مقدمة وسيطة او لا يستعمل مقدمة وسيطة','common_snippet':'تنحصر القسمة الاولى'},
 {'connection':49,'split_pid':'4B86E51A','branch1_pids':['48E89625'],'branch2_pids':['67175E03','452747FB','329EB6F0','3B67A01B'],'common_pid':'3388AF47','split_snippet':'اما ان تتحقق ت٣ في كل مقدمة وسيطة عاملة او لا تتحقق في كلها','common_snippet':'تنحصر كل طريق متوسط'},
 {'connection':52,'split_pid':'7FBFF498','branch1_pids':['691EDD11'],'branch2_pids':['00269998'],'common_pid':'0C08F308','split_snippet':'كل اشتقاق برهاني للوجوب الموضوعي يكشف جسرا معياريا','common_snippet':'ولا يبقى فرع ثالث'},
 {'connection':53,'split_pid':'38A09B28','branch1_pids':['07DB8B62'],'branch2_pids':['508809EC'],'common_pid':'74A1006C','split_snippet':'فينتفي فرض انتاج ت٨ من الحزمة الاداتية المحايدة وحدها','common_snippet':'تنحصر طرق تحويل الترجيح الاداتي'},
]
def txt(x):return ''.join((n.text or '') for n in x.iter() if n.tag in (W+'t',M+'t'))
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption');return x.get(W+'val','') if x is not None else ''
def style(p):
 x=p.find(W+'pPr/'+W+'pStyle');return x.get(W+'val','') if x is not None else ''
def wasl_num(s):
 m=re.fullmatch(r'الوصل\s+([٠-٩0-9]+)',' '.join(s.split()))
 return int(m.group(1).translate(DIG)) if m else None
def spans(root):
 body=root.find(W+'body');kids=list(body);heads=[]
 for i,ch in enumerate(kids):
  if ch.tag!=W+'p':continue
  n=wasl_num(txt(ch))
  if style(ch)=='Heading3' and n is not None:heads.append((n,i,ch))
 out={}
 for pos,(n,i,p) in enumerate(heads):
  if not 45<=n<=54:continue
  end=heads[pos+1][1] if pos+1<len(heads) else len(kids)
  if pos+1>=len(heads):
   for j in range(i+1,len(kids)):
    if kids[j].tag==W+'p' and style(kids[j]) in ('Heading1','Heading2'):
     end=j;break
  out[n]=(i,end,p)
 return body,kids,heads,out
def p_by_pid(root,pid):
 xs=[p for p in root.iter(W+'p') if p.get(PID)==pid];assert len(xs)==1,(pid,len(xs));return xs[0]
def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--apply-report',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args()
 r=json.loads(a.apply_report.read_text(encoding='utf-8'));assert r['status']=='applied_verified_ethics_root_exhaustive_divisions'
 assert r['root_division_count']==7 and r['missing_requested_connections']==[55]
 with ZipFile(a.word) as z:
  assert z.testzip() is None;root=E.fromstring(z.read('word/document.xml'),E.XMLParser(huge_tree=True))
 body,kids,heads,bounds=spans(root)
 available=[n for n,_,_ in heads if 40<=n<=60]
 assert all(n in bounds for n in range(45,55)),sorted(bounds)
 assert 55 not in [n for n,_,_ in heads],available
 rows=[];root_total=continuation_total=0
 for n in range(45,55):
  a0,b0,_=bounds[n];region=kids[a0:b0]
  rc=sum(1 for ch in region for t in ch.iter(W+'tbl') if cap(t)==OUTER)
  cc=sum(1 for ch in region for t in ch.iter(W+'tbl') if cap(t)=='ContinuationExhaustiveDivision')
  assert rc==EXPECTED_ROOT[n],(n,rc,EXPECTED_ROOT[n])
  assert cc==EXPECTED_CONTINUATION[n],(n,cc,EXPECTED_CONTINUATION[n])
  root_total+=rc;continuation_total+=cc;rows.append({'connection':n,'new_root_divisions':rc,'existing_continuation_divisions':cc,'total_divisions':rc+cc})
 assert root_total==7 and continuation_total==3
 outers=[t for t in root.iter(W+'tbl') if cap(t)==OUTER];assert len(outers)==7
 assert sum(1 for t in root.iter(W+'tbl') if cap(t)==BRANCHES)==7
 assert sum(1 for t in root.iter(W+'tbl') if cap(t)==CONNECTOR)==14
 expected_by_split={x['split_pid']:x for x in EXPECTED}
 seen=set()
 for outer in outers:
  tr=outer.find(W+'tr');assert tr is not None and tr.find(W+'trPr/'+W+'cantSplit') is not None
  bt=next((t for t in outer.iter(W+'tbl') if cap(t)==BRANCHES),None);assert bt is not None
  bidi=bt.find(W+'tblPr/'+W+'bidiVisual');assert bidi is not None and bidi.get(W+'val') not in ('0','false','off')
  cells=bt.find(W+'tr').findall(W+'tc');assert len(cells)==2
  bpids=[[p.get(PID) for p in c.findall(W+'p') if p.get(PID)] for c in cells]
  match=None
  for e in EXPECTED:
   if bpids==[e['branch1_pids'],e['branch2_pids']]:match=e;break
  assert match is not None,bpids
  assert match['split_pid'] not in seen;seen.add(match['split_pid'])
  split=p_by_pid(root,match['split_pid']);common=p_by_pid(root,match['common_pid'])
  assert match['split_snippet'] in txt(split),(match['split_pid'],txt(split))
  assert match['common_snippet'] in txt(common),(match['common_pid'],txt(common))
  assert split.getparent() is body and common.getparent() is body,(match['split_pid'],match['common_pid'])
  assert len(bpids[0])<=4 and len(bpids[1])<=4,bpids
 assert seen==set(expected_by_split)
 report={'status':'verified_word_connections_45_through_55','boundary_source':'actual Word Heading3 connection titles','requested_connections':list(range(45,56)),'available_word_connections':available,'missing_requested_connections':[55],'new_ethics_root_divisions':root_total,'preexisting_continuation_divisions_45_46':continuation_total,'total_visible_range_divisions':root_total+continuation_total,'per_connection':rows,'root_connectors':14,'branch_tables':7,'rtl_branch_order_fixed':True,'cant_split_blocks':7,'logical_fail_closed_connections':[50,51,54,55],'word_sha256':hashlib.sha256(a.word.read_bytes()).hexdigest()}
 a.out.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,ensure_ascii=False))
if __name__=='__main__':main()
