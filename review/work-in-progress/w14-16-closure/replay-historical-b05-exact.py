#!/usr/bin/env python3
"""Recreate the historical b05 exactly in an isolated writable directory.
Run only with verified old-reviewed and counterpart3209 actual files.
No main branch modification; downloads historical authorized repository content."""
import argparse,base64,concurrent.futures,hashlib,io,pathlib,shutil,subprocess,sys,tarfile,urllib.request
P=pathlib.Path
SHA=lambda p:hashlib.sha256(P(p).read_bytes()).hexdigest()
BASE='https://raw.githubusercontent.com/theholyhummer/axiomatic-review/'
BR='work/dot-w14-16-checkpoints'
DB='review/work-in-progress/w14-16/'
IR='work/dot-intro-preliminaries'
def fetch(branch,path):
 with urllib.request.urlopen(BASE+branch+'/'+path,timeout=120)as r:return r.read()
def main():
 ap=argparse.ArgumentParser()
 ap.add_argument('--workspace',type=P,required=True)
 ap.add_argument('--historical-reviewed',type=P,required=True)
 ap.add_argument('--counterpart3209',type=P,required=True)
 a=ap.parse_args();w=a.workspace.resolve()
 assert SHA(a.historical_reviewed)=='38382a6246d335ae4376d88e7f5c1be74e4adc7dde369094be4bc91263f9c6d4'
 assert SHA(a.counterpart3209)=='bb17e6355be3fef5d5bb8e509dbf354c57878440f5cb0162a324941a4d82e2b2'
 w.mkdir(parents=True,exist_ok=True);d=w/'colleague-w14-16';d.mkdir(exist_ok=True)
 (w/'recovery').mkdir(exist_ok=True);(w/'colleague-w8-20').mkdir(exist_ok=True)
 for target,src in [(w/'recovery/r2-reviewed.docx',a.historical_reviewed),(w/'colleague-w8-20/candidate3209-r24-NOT-FINAL.docx',a.counterpart3209)]:
  if not target.exists():target.symlink_to(src.resolve())
  assert SHA(target)==SHA(src)
 scripts=['apply-final-ledger-from-base.py','native-review-candidate-621.json','insert-verified-signals.py','native-insertion-ledger.json','native-insertion-model-reviewed-88.json','repair-native-fitch-scope.py']
 jobs=[(BR,DB+k,d/k)for k in scripts]+[(BR,'scripts/continuous_fitch.py',d/'continuous_fitch.py')]
 for i in range(13):
  name=f'final-patch-ledger-{i:02d}.json';jobs.append((BR,DB+'final-patch-ledger/'+name,d/'final-patch-ledger'/name))
 archives=[
 (BR,DB+'contrast-corrections-2349.tar.gz.b64','8cd7e3bbac6d0f01363fb0e4e270ea9f78f08c8e1606ba6e42bcbfa7a276821e'),
 (BR,'review/w14-delta-b01-checkpoint.tar.gz.b64','ddbf29afc2af43e699642770390b4fb953d73f66fc1d3ff1dae0758ebe94b8b6'),
 (BR,DB+'w15-defsplit-checkpoint.tar.gz.b64','2cc4017ab72e054f4e4363088bc3363d3aa40378af126a1838aa7eecc19174cc'),
 (BR,DB+'w15-b02-checkpoint.tar.gz.b64','fe812df1ae484c911143ec73e0c2d91297534b5a7a2d494c609142217e292c93'),
 (BR,DB+'w16-postulates-checkpoint.tar.gz.part00.b64','0001ac36c74aa42380e1ddc2f568807ade44fabb652c4d090c3584ff79b43f0d'),
 (BR,DB+'w16-b03-checkpoint.tar.gz.b64','551684b3045c80c2f3aae9bc2b447099322783c7ce2792131b716add4edb580a'),
 (IR,'review/work-in-progress/intro-qabli-0-2/w14-16-title-layout-checkpoint.tar.gz.b64.part000','80334ebc289b2395e0a92dd31289055c0f6c7c0ae23d7ac66e03f9a9fb77468d')]
 def write(k):
  br,p,dest=k;dest.parent.mkdir(parents=True,exist_ok=True);data=fetch(br,p)
  if not dest.exists():dest.write_bytes(data)
  assert dest.read_bytes()==data
 def extract(k):
  br,p,h=k;data=base64.b64decode(fetch(br,p));assert hashlib.sha256(data).hexdigest()==h
  with tarfile.open(fileobj=io.BytesIO(data))as t:
   for m in t.getmembers():
    assert m.isfile() and pathlib.Path(m.name).name==m.name
    dest=d/m.name;payload=t.extractfile(m).read()
    if not dest.exists():dest.write_bytes(payload)
    assert dest.read_bytes()==payload
 with concurrent.futures.ThreadPoolExecutor(max_workers=6)as ex:list(ex.map(write,jobs))
 with concurrent.futures.ThreadPoolExecutor(max_workers=4)as ex:list(ex.map(extract,archives))
 ladder=[
 ('apply-final-ledger-from-base.py',['colleague-w14-16/native-review-candidate-621.json'],'w14-16-native-existing-pilot.docx','a5241741204d8806156fb3fbc88c73e8a69c830184d20f08db56d155ded583f5'),
 ('insert-verified-signals.py',['colleague-w14-16/w14-16-native-existing-pilot.docx','colleague-w14-16/native-insertion-model-reviewed-88.json'],'w14-16-native-insertion-pilot.docx','7fb08d7add190ed046631bcded17b31e88fcd8f2351d0e09652ca7a28e5ded22'),
 ('repair-native-fitch-scope.py',[],'w14-16-native-fitch-candidate.docx','11870f5deb04045e557fc0d755cf37e7fcd5e88a65f2185799a2d3db2ecc9a4b'),
 ('apply-contrast.py',[],'w14-16-contrast-pilot.docx','c994e9edbb96f8096289445773af51b4c321d13552dadcd3b2967e50e91a9a44'),
 ('w16-postulates-apply.py',[],'w14-16-postulate-candidate.docx','9bd652373909e30b3211991e39a6960da68adc9bad2a81d7302db97f1cc0d615'),
 ('w14-delta-apply.py',[],'w14-16-delta-b01.docx','8dc82b9b16a17d0a9b8430d0eeab539e8c5f44bfe10d0b7b1725d435c0f60009'),
 ('w15-defsplit-apply.py',[],'w14-16-w15-defsplit.docx','62570904f461321a41942ce57747fd5307e5f63e102e45fa9eef8e039c65a4b7'),
 ('w15-delta-b02-apply.py',[],'w14-16-w15-delta-b02.docx','8f4f4b56fc07d3a3b9b36962eb3044a2374c315f7ef298dbcfe1361f9e94ec93'),
 ('w16-delta-b03-apply.py',[],'w14-16-w16-delta-b03.docx','f4b68c5fefcc272fb4736abfe52e026ce7d811ddcf20bb6f2ca145ec5f0c03a3'),
 ('title-width-b04.py',[],'w14-16-w16-delta-b04-layout.docx','84f59f06c491c7e4bdaaa3d6d55b41974bd80be98fb5d4ce57374dc615e3aa52'),
 ('title-keep-b05.py',[],'w14-16-w16-delta-b05-layout.docx','7256b8fcb10ab55046b28c85bedc64449ee33f66289a53c26e9803a4ef3322b4')]
 for script,argv,out,h in ladder:
  dest=d/out
  if not dest.exists():subprocess.run([sys.executable,'-B',str(d/script),*argv],cwd=w,check=True)
  got=SHA(dest);print(out,got,flush=True)
  assert got==h,('Historical exact mismatch, stop rather than modifying source or guard',out,got,h)
 print('EXACT B05:',str(d/ladder[-1][2]),flush=True)
if __name__=='__main__':main()
