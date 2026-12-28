#!/usr/bin/env python3
"""Restore exact W17–18 v3 in isolated directory; pinned public raw downloads, no credentials/main edits."""
from pathlib import Path
import sys,hashlib,json,urllib.request,concurrent.futures,time,subprocess,os,shutil
assert len(sys.argv)==3,'python restore-W17-W18-v3.py recovery/r2-reviewed.docx NEW_ISOLATED_DIR'
base=Path(sys.argv[1]).resolve();root=Path(sys.argv[2]).resolve()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(base.read_bytes())=='0f8bc664001a9e2bfd36166208f2138f609b1be1d52c4c478b8f714040d7ef96'
assert not root.exists() or not any(root.iterdir()),'choose empty isolated root'
D=root/'w17-18-recovery';D.mkdir(parents=True,exist_ok=True);(root/'recovery').mkdir(exist_ok=True)
# File copy, not symlink; never alter source.
shutil.copyfile(base,root/'recovery/r2-reviewed.docx')
manifest={"approved-insert.json":{"dir":"w17-18-reconciliation-3209","sha":"5aed7af5a9a0e73f30c9bcec37c2b6899031b59f"},"approved-existing.json":{"dir":"w17-18-reconciliation-3209","sha":"0e86d7df6697cefb7ce7532b462892f16257a26f"},"continuous_fitch.py":{"dir":"w17-18-reconciliation-3209","sha":"8b74fc07f52362f2182856f60a24ae5f807f0b49"},"reconcile-native.py":{"dir":"w17-18-reconciliation-3209","sha":"10af804f049b3c7929b38dab861a5be8aebf3fe7"},"internal-B.txt":{"dir":"w17-18-reconciliation-3209","sha":"5bfb40f7a372c1bf9d7fec8d27c273835cf55d1d"},"approved-style.json":{"dir":"w17-18-reconciliation-3209","sha":"8578eb277d3e3457b56b075cba89cb42a5009308"},"reconciliation-drafts.json":{"dir":"w17-18-reconciliation-3209","sha":"d6c8937fdaa9f06bb51abf81541237422d457036"},"replay-existing.py":{"dir":"w17-18-reconciliation-3209","sha":"42d1e08f5b18570ae301c503112952e539ba491c"},"replay-style.py":{"dir":"w17-18-reconciliation-3209","sha":"fbb68c926d65fb7997f43f164f09ead5b1b9359f"},"w17-native-doctrine-ledger.json":{"dir":"w17-18-reconciliation-3209","sha":"4da40c2a63a482daab30c514bb38aa887efbbf95"},"insert-doctrine.py":{"dir":"w17-18","sha":"f7b960e4aa0a1b1dbe81fc5b670684c73751c978"},"repair-fitch.py":{"dir":"w17-18","sha":"528ae90435237dd8cfee176491274b61dee9f0eb"},"contrastive-style-corrections.json":{"dir":"w17-18","sha":"444d4093b16a1d690b88b032066c812de5022fbf"},"w17-native-doctrine-meta.json":{"dir":"w17-18","sha":"27f2f8bf572bc52e3d85dcc06522c4491dde86ef"},"final-patch-ledger-06.json":{"dir":"w17-18","sha":"86593d1be730f5bd806fd2e91254606772623c20"},"final-patch-ledger-02.json":{"dir":"w17-18","sha":"a7b3387662c222fd684c94a2c8235b530a276bcf"},"final-patch-ledger-04.json":{"dir":"w17-18","sha":"130e9efcc64839ae225ecb7c870f22b6af75461e"},"final-patch-ledger-01.json":{"dir":"w17-18","sha":"ed2ee9cec697e73ed565c8e18febf75990512ef1"},"final-patch-ledger-03.json":{"dir":"w17-18","sha":"58aa0dc7b5804ace3e7e4eaff90d7a9a522c1430"},"final-patch-ledger-05.json":{"dir":"w17-18","sha":"4fc769f5eaee60529e243d9799b110c7a07d8e0e"},"final-patch-ledger-00.json":{"dir":"w17-18","sha":"5ab290b52dd65a9525f63cb48a0a775563b1e94a"},"w17-native-doctrine-entries-03.json":{"dir":"w17-18","sha":"6dd57609b4ca0c8b549a8cf5f2c784ddb1eb6bdc"},"w17-native-doctrine-entries-01.json":{"dir":"w17-18","sha":"d02277c189361e413661a3c0c809eecccda578c1"},"w17-native-doctrine-entries-00.json":{"dir":"w17-18","sha":"05ab3182a9892b4e7951e2dfcc6f222b3a400683"},"w17-native-doctrine-entries-04.json":{"dir":"w17-18","sha":"c2f9b79ce17579f0a5465fab703db9d15ff7a756"},"w17-native-doctrine-entries-02.json":{"dir":"w17-18","sha":"f31feb9d6cd39d4e4e09d5997ac4b5502ee22023"}}
cache=Path(os.getenv('W17_RECOVERY_CACHE',str(root.parent/'w17-raw-blob-cache')));cache.mkdir(parents=True,exist_ok=True)
pre='https://raw.githubusercontent.com/theholyhummer/axiomatic-review/82b707db54ca870a935e7fa75e551cafa8fcb6a2/review/work-in-progress/'
def get(pair):
 n,e=pair;cp=cache/e['sha']
 for i in range(3):
  try:
   if cp.exists():raw=cp.read_bytes()
   else:
    with urllib.request.urlopen(pre+e['dir']+'/'+n,timeout=45) as r:raw=r.read()
   assert hashlib.sha1(('blob '+str(len(raw))+'\0').encode()+raw).hexdigest()==e['sha'],n
   if not cp.exists():cp.write_bytes(raw)
   (D/n).write_bytes(raw);return n
  except Exception:
   if i==2:raise
   time.sleep(i+1)
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:print('Restored',len(list(pool.map(get,manifest.items()))),'locked source files',flush=True)
steps=[('replay-existing.py',['approved-existing.json'],'w17-18-native-existing-pilot.docx'),('insert-doctrine.py',['w17-18-native-existing-pilot.docx','approved-insert.json'],'w17-18-native-insertion-pilot.docx'),('repair-fitch.py',[],'w17-18-native-fitch-candidate.docx'),('replay-style.py',['approved-style.json'],'w17-18-native-style-candidate.docx'),('reconcile-native.py',['w17-18-native-style-candidate.docx','reconciled-pilot.docx'],'reconciled-pilot.docx')]
results=[]
for name,args,out in steps:
 subprocess.run([sys.executable,str(D/name)]+[str(D/a)for a in args],cwd=root,check=True);h=sha((D/out).read_bytes());results.append({'step':name,'candidate':out,'sha256':h});print(name,h,flush=True)
assert results[-1]['sha256']=='b1abb7bc3dc0d6fecd9b27d3c89d63aa2a6e7b44c30b53343fc6b57354fccc51',results
(D/'restore-chain.json').write_text(json.dumps(results,indent=2))
print('Exact v3 recovered',results[-1]['sha256'],flush=True)
