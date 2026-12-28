#!/usr/bin/env python3
# Exact W12–13 reconstruction of already verified material, plus previous last 2 local candidate steps.
# No new philosophy. Execute from a writable directory with source files already restored.
import sys,hashlib,subprocess,concurrent.futures,base64,tarfile,io,json
from pathlib import Path
src=Path(sys.argv[1]).resolve();col=Path(sys.argv[2]).resolve();work=Path(sys.argv[3]).resolve()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(src)=='38382a6246d335ae4376d88e7f5c1be74e4adc7dde369094be4bc91263f9c6d4'
assert sha(col)=='bb17e6355be3fef5d5bb8e509dbf354c57878440f5cb0162a324941a4d82e2b2'
work.mkdir(parents=True,exist_ok=True)
def link(target,name):
 p=work/name;p.parent.mkdir(parents=True,exist_ok=True)
 if not p.exists():p.symlink_to(target)
 assert sha(p)==sha(target)
link(src,'colleague-w14-16/base.docx');link(col,'colleague-w8-20/candidate3209-r24-NOT-FINAL.docx')
D=work/'w12-13-recovery';D.mkdir(exist_ok=True);F=D/'files';F.mkdir(exist_ok=True)
R='review/work-in-progress/dot-w12-13/'
ref='3623395348f66d098df6da16e478ee292d278801'
prior='39ea0db4c5ee7a11a5c25ab8389c7f655f320d86'
def get(name,ref=ref):
 return subprocess.check_output(['curl','-fsSL','--retry','2','--max-time','60',f'https://raw.githubusercontent.com/theholyhummer/axiomatic-review/{ref}/{R}{name}'])
def unpack(parts,expected):
 b=base64.b64decode(b''.join(get(p) for p in parts));assert hashlib.sha256(b).hexdigest()==expected
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:gz') as t:return {m.name:t.extractfile(m).read() for m in t.getmembers() if m.isfile()}
# Preserve exact archive final 59 text and 14 headings fix, not the earlier first draft TSV.
a=unpack(['actual59-reconstructed.tar.gz.b64.part000','actual59-reconstructed.tar.gz.b64.part001'],'f3c75b865abcc22981d5e27618b82e3c29710d8ac2d7d9a376325fd05db22395')
b=unpack(['layout59-checkpoint.tar.gz.b64'],'4e36ce92a036c2a73894a5869c0d7f0f9cc217ff822c86c7c791a02d3684a0e9')
for k in ('recovery-reconstruct485.py','recovery-insert59.py','new-critique-revisions.tsv'):
 (D/k).write_bytes(a[k])
(D/'fix59-headings.py').write_bytes(b['fix59-headings.py'])
files=[f'native-rows-{i:02}.json'for i in range(1,10)]+['native-pilot-report.json','native-extra-selection.json','native-pilot-extra-report.json','style-round2-selection.json','style-round2-report.json','native-closure-selection.json','closure-54-report.json','native-closure-003-selection.json','closure-26-report.json','native-closure-004-selection.json','closure-19-report.json','native-closure-005-selection.json','closure-12-report.json']
def oldfile(k):
 p=F/k
 if not p.exists():p.write_bytes(get(k,prior))
with concurrent.futures.ThreadPoolExecutor(6) as ex:list(ex.map(oldfile,files))
def run(script,*args):
 subprocess.run([sys.executable,str(script),*map(str,args)],cwd=work,check=True)
def expect(path,expected):
 assert sha(path)==expected,(path,sha(path),expected);print('EXACT',path.name,expected,flush=True)
run(D/'recovery-reconstruct485.py')
expect(D/'prior485-reconciled.docx','431f60620a1c5059562c96499a8e803275862d2195fb4dcac340ba34d59fbc60')
run(D/'recovery-insert59.py')
expect(D/'prior485-additions59.docx','3bb8ab156d008f608579ab28430e1a02552a183bafb4753f346a108a0cd35f14')
run(D/'fix59-headings.py')
expect(D/'prior485-additions59-layout.docx','4ec686532fc123ae6c7d462d2bc53def7dd8157e667d111779931b12b4a53559')
N=D/'root-new';N.mkdir(exist_ok=True)
builders=['build-local14-native.py','build-source41-native.py','build-w13-local3-native.py','build-original-note2-native.py','build-w13-local2-native.py']
data=['recovery-local-repairs-14-final-locked.json','recovery-source-specific-objections-41-rows.json','recovery-new41-book-locks.json','w13-local-mediation-three-locked.json','actual-3-original-note-audit.json','w13-local-mediation-section2-two-locked.json']
def newfile(k):(N/k).write_bytes(get(k))
with concurrent.futures.ThreadPoolExecutor(6) as ex:list(ex.map(newfile,builders+data))
cur=D/'prior485-additions59-layout.docx'
seq=[(builders[0],'local14-native.docx','eb919e63a94a4d9f641b02912ed1060fcc45e98d8e12828b5369bdb227d4c063',False),(builders[1],'source41-native.docx','a6780522a234b629dfe404ae1285b25c18fbfaf0df2933356e58a6557c3b91a4',False),(builders[2],'local3-cumulative-native.docx','cd3dabfda9ceaa1b792de8af73034e12282d827e6128792545e6aa5cbeceb25f',True),(builders[3],'notes-cumulative-native.docx','2d36f1a64ef07c2e11a8a6c3126d538dddd6b5aad3d42da4535dcbb50b573472',True),(builders[4],'local2-cumulative-native.docx','4ab84747e623a7727bc5f9e63f83c234e0648b0c5e0d4453208a0253ec097733',True)]
for s,p,h,needs in seq:
 dst=N/p;args=['--base',cur,'--output',dst]
 if needs:args+=['--base-sha',sha(cur)]
 run(N/s,*args);expect(dst,h);cur=dst
print('All restored exact. Last local2 is prior verified native candidate only; independent model/render gates remain.',flush=True)
