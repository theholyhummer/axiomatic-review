#!/usr/bin/env python3
"""Read-only GitHub fetch and isolated W08–11 reconstruction. No main publish.
Usage: python restore-W08-B26.py /path/38382-base.docx /path/new-isolated-dir [--local-drafts]
Optional W08_RECOVERY_CACHE=<directory> with exact raw Git blobs named by SHA, or authenticated gh CLI.
"""
import sys,io,json,os,subprocess,base64,tarfile,hashlib,urllib.request,time,concurrent.futures
from pathlib import Path
assert len(sys.argv)>=3
base_path=Path(sys.argv[1]).resolve();outdir=Path(sys.argv[2]).resolve()
assert base_path.is_file(); assert not outdir.exists() or not any(outdir.iterdir()),"choose empty independent output directory"
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(base_path.read_bytes())=='38382a6246d335ae4376d88e7f5c1be74e4adc7dde369094be4bc91263f9c6d4'
repo='theholyhummer/axiomatic-review'
cache=Path(os.environ['W08_RECOVERY_CACHE']) if 'W08_RECOVERY_CACHE' in os.environ else outdir.parent/'w08-raw-blob-cache'
cache.mkdir(parents=True,exist_ok=True)
urls={"a56909e8916ce49e6be1d94bde39ab60d4aa22e0":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w08-native-safe-selection-b02.json","f6466f3a988c4c490178a8bcf0ef34c5d120ed9e":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w08-native-safe-selection-b03.json","118a8b4a0220226944546235b9cc7640fb1c226b":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w08-native-safe-selection.json","986736da5e78cc6a76747b05ebdf8cc323aaeb64":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w09-native-safe-selection-b02.json","792d0751e10a5516df53a0af6feba7d3a991af15":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w09-native-safe-selection-b03.json","d823544fcd86b1f6d2e121f288ae37a936edabad":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w09-native-safe-selection.json","5fe6d1101f82c55aa38bb2ab533f7ca8211ac5d2":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w10-native-safe-selection-b02.json","96d11255ff5bc3d11ec7de7c9eba8f7efb6fa938":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w10-native-safe-selection-b03.json","df8daf60075b937fde132d11ac44a033472282d7":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w10-native-safe-selection.json","5a0fc90ededc3bc679846f7870c7cacfb8cf711b":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w11-native-safe-selection-b02.json","23d85706686af1e82f1f6f0e4c26122ce7098154":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w11-native-safe-selection.json","1dfd7243c18e8fe423e234259aab46b7bdd03f3a":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w08-native-safe-selection-b05.json","9a440c0451136380d76f2d5aeab4a2821ca15f3b":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w08-11-shared-m2-native.json","c4b2c20b82ecce0214d9f06cc7ec76ee954a4d5c":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w08-native-safe-selection-b06-v2.json","3be6bab0393d6b09102b3245f9150750204fb112":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w08-native-safe-selection-b04-v2.json","cad7bc51f5f7c4f90f907c0f927b83afde04df72":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w08-native-safe-selection-b08-v2.json","438976c442e8766fc0c2c077dfbd6303bb20fa69":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w08-native-safe-selection-b09.json","bd97980d29d2328a08eda3329728199cb4deb772":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w08-native-safe-selection-b10.json","a3562ab8a2817ba0d5fe17229e15105688246604":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w08-native-safe-selection-b07-v2.json","b86653e30686ab48246dcb253ed14084642a1864":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w10-native-safe-selection-b05-v2.json","35e733903b658ad9f2bdf4dfe00979ec1bb9904c":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w10-native-safe-selection-b04-v2.json","866854559df664e680c7444267e02ceaacdad48b":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w10-first-bearer-exhaustive-source-locks.json","6294c006ad917876f88ae7a704ea856af26e4034":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w09-native-safe-selection-b04.json","257af213888371ba55d29dc8368c9804f3528a52":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w10-native-safe-selection-b08.json","484eb5a6318a560d6a365985e806a43486d9beac":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w10-w11-q13-source-locks.json","4ad7a9a7ed41d094ec75c6c8fcda1b34cb59a49d":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w10-native-safe-selection-b06.json","ff1d3856418e65dde4d4846080625d04c6eb1530":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w10-native-safe-selection-b07-v2.json","6376e48fbd8a093192aabeea214b3e3d73c30ef4":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w11-native-safe-selection-b04-v2.json","1180b3cefdb99299ebedb9fba4fdabdf903399f8":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/6c2d0676b53ee15eb6f5f0b9eeeddba27d647b96/review/work-in-progress/w11-native-safe-selection-b03.json","55cf85e2fc3290a4960eb4d421e382ab9c5376e8":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/497a5760/review/work-in-progress/w10-b08-w11-b04-v2-source-locks-supplement.json","3674f5e718d066240be58baf26f8dc51cdfc04f8":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/810c495616d141da9b89dd0767781a32727f475d/review/work-in-progress/intro-qabli-0-2/w08-11-style-resolved-pilot.tar.gz","6ad14bbcbc8179a5c8c166244077e78189553158":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/810c495616d141da9b89dd0767781a32727f475d/review/work-in-progress/intro-qabli-0-2/w08-11-expanded-486.tar.gz.b64","3387ad53340d79003dcd4fbffd0b742133f1f4cf":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/farras-b01-b02-native.tar.gz.b64","345421fd0f0dcb512d16c0e3475497d06642082d":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/farras-b03-b04-native.tar.gz.b64","b6ebc7130b03aa5199854287634dc086c1f4d53d":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/farras-b05-b06-native.tar.gz.b64","55a5928264b995a1651cb7646066282b9290e2f6":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/farras-b07-b08-native.tar.gz.b64","f975bf09278a7165eb0bf3ef5b3b9eb1324381d7":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/farras-b09-b10-native.tar.gz.b64","ee4cd5eadd7e5dbf31aa5035f3356ddf37601bc6":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/farras-b11-b12-native.tar.gz.b64","ac621d8f649a1562fd6c6357cb8a17e03e325f70":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/farras-b13-b14-native.tar.gz.b64","c6367ec56ac0b440337016d28d49b2a92c0dd0e0":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/farras-b15-b16-native.tar.gz.b64","2a684686e1a46a54d5f440dab7b28139a4800fbf":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/farras-b17-b18-native.tar.gz.b64","43f90f6dfabe41f3a7c6fcef5f8996e485b6c478":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/farras-b19-b20-native.tar.gz.b64","38e00fa0b7a4a5b05be6925384d9bc9ba546b02c":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/farras-b21-b22-native.tar.gz.b64","f77d08bc353859574704b958f4eb7479f8d9d4f7":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/remaining-b01-b02-native.tar.gz.b64","e0ab53917e98648c0c87715f5d0e252ed6cb1129":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/remaining-b03-b04-native.tar.gz.b64","0482bce844383e88559d6d6d0b14e78a224446b1":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/remaining-b05-b06-native.tar.gz.b64","334046df9faecd910028e34e12a2d542c272dbcc":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/remaining-b07-b08-native.tar.gz.b64","af413e644667d7a6b93250d151ab8d4fe82f0a86":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/remaining-b09-b10-native.tar.gz.b64","f1da834a6e27f87ab8d76b816c4e205334940068":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/remaining-b11-b12-native.tar.gz.b64","54b336027e022607e2ef90744b2c76ea1c65015d":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/remaining-b13-b14-native.tar.gz.b64","c7a99a1a41e5e7d16d439b4c09259646c06776b4":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/remaining-b15-b16-native.tar.gz.b64","57d18003e886b79207616eee9bd1bb3a2b406216":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/remaining-b17-b18-native.tar.gz.b64","593fc377ecdb7d38aa8519d6cf827ba1c3ec14eb":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/remaining-b19-b20-native.tar.gz.b64","e4ebad7c8740c3b0c1d77356e9a8aa83012f401a":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/priority23-native.tar.gz.b64","eb3315aebb6aa3edb3fbcbdc7031b5aff8524e1d":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/recovery-b23-ledger-native.tar.gz.b64","38e89def129851f813c347def41313fa1ffc4bda":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/recovery-b24-resolved-holds.tar.gz.b64","d51a8382a29dacaa24f888d7ca93f6ae54760e4b":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/recovery-b25-prose-colleague-comparison.tar.gz.b64","b7dd636cd46a9b526b18a33972cb67a0c5acdcf5":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/fb5ddb29f323f3e4d03feb4cc7d4ffab39ffbc75/review/work-in-progress/w08-11-style-audit/recovery-b26-style-refinement-final-coverage.tar.gz.b64","9c5a15e877c2bbc8c16f3625eb8ca3ec0470d381":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/8878211530bc0813889fe13e5bc8ee3993829cc3/review/work-in-progress/w08-11-style-audit/recovery-W10-firstness-local-native-builder.py","9f184c23976a2a1c60dfcb515636d1afa564e97e":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/8ab0c4c46083df1366597d3cba0c22e33cdbd564/review/work-in-progress/w08-11-style-audit/recovery-W11-prefix-native-builder.py","8e12291a7a33261bbaf35a3eeced74581150295c":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/33ae6b1bebd2ad2f6bfd3bfe51543de3a9ea7d3a/review/work-in-progress/w08-11-style-audit/recovery-W11-m2-definition-logic-source-drafts-NOT-APPLIED.tsv","f1b65574838d78d299d7f9d8f999e102397a1bed":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/753fc5091d6e8d9c3aee83440122a4993fce25b7/review/work-in-progress/w08-11-style-audit/recovery-W10-lemma1-17-local-proof-drafts-NOT-APPLIED.tsv","63b01278f527f4747b232684e27cad883ecea136":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/d1038447b501f6a5c42b4aee79eb9e57ff7c0f7a/review/work-in-progress/w08-11-style-audit/recovery-W11-proof3-prefix-countermodel-NOT-APPLIED.tsv","4e83278f9f6721fa3475900e48a159f6ed09ff17":"https://raw.githubusercontent.com/theholyhummer/axiomatic-review/ea059415df8b75c22044369a7a5e6575b6320484/review/work-in-progress/w08-11-style-audit/recovery-W10-13-shared-root-closure-audit.md"}
raw_memory={}
def download(git_sha):
 for tries in range(3):
  try:
   cp=cache/git_sha
   if cp.exists():raw=cp.read_bytes()
   else:
    with urllib.request.urlopen(urls[git_sha],timeout=45) as response:raw=response.read()
   assert hashlib.sha1(('blob '+str(len(raw))+'\0').encode()+raw).hexdigest()==git_sha,git_sha
   if not cp.exists():cp.write_bytes(raw)
   return git_sha,raw
  except Exception:
   if tries==2:raise
   time.sleep(tries+1)
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
 for k,v in pool.map(download,urls):raw_memory[k]=v
 assert len(raw_memory)==len(urls)
print('Raw Git blobs fetched and SHA locked',len(raw_memory),flush=True)
def blob(git_sha):
 if cache and (cache/git_sha).exists():raw=(cache/git_sha).read_bytes()
 else:raw=raw_memory[git_sha]
 assert hashlib.sha1(('blob '+str(len(raw))+'\0').encode()+raw).hexdigest()==git_sha,git_sha
 return raw
def files(raw):
 with tarfile.open(fileobj=io.BytesIO(raw),mode='r:gz') as t:return {m.name:t.extractfile(m).read() for m in t.getmembers() if m.isfile()}
early=files(blob('3674f5e718d066240be58baf26f8dc51cdfc04f8'))
expanded=files(base64.b64decode(blob('6ad14bbcbc8179a5c8c166244077e78189553158')))
initial=json.loads(early['selection-manifest.json']);extra=json.loads(expanded['additional-selection-manifest.json'])
selections={}
for item in initial+extra:
 name=item['name'];git_sha=item['sha'] or '55cf85e2fc3290a4960eb4d421e382ab9c5376e8'
 raw=blob(git_sha)
 if item.get('local_sha256') and sha(raw)!=item['local_sha256']:
  # This temporary supplement's historical local file hash differs from the exact
  # Git object recorded at 497a5760. Verified directly and full 486+26 candidate
  # SHA reproduced independently using precisely this Git object. No broad exception.
  assert (name,git_sha,item['local_sha256'],sha(raw))==('w10-b08-w11-b04-v2-source-locks-supplement.json','55cf85e2fc3290a4960eb4d421e382ab9c5376e8','6cb1facbedad018a14b8ad56a35922ef428ab3a797261915ca74b139c999510d','0e45ef50a075c27d4defb2ce3bbea01a451039db15af272c32449b2f2ff83b90'),(name,item['local_sha256'],sha(raw))
  print('Explicit historical local hash exception',name,'Git',git_sha,'recorded-local',item['local_sha256'],'actual-Git-SHA256',sha(raw),flush=True)
 selections[name]=raw.decode()
selections['w11-b02-additional-source-locks.json']=early['w11-b02-additional-source-locks.json'].decode()
archive_shas={"farras-b01-b02-native.tar.gz.b64":"3387ad53340d79003dcd4fbffd0b742133f1f4cf","farras-b03-b04-native.tar.gz.b64":"345421fd0f0dcb512d16c0e3475497d06642082d","farras-b05-b06-native.tar.gz.b64":"b6ebc7130b03aa5199854287634dc086c1f4d53d","farras-b07-b08-native.tar.gz.b64":"55a5928264b995a1651cb7646066282b9290e2f6","farras-b09-b10-native.tar.gz.b64":"f975bf09278a7165eb0bf3ef5b3b9eb1324381d7","farras-b11-b12-native.tar.gz.b64":"ee4cd5eadd7e5dbf31aa5035f3356ddf37601bc6","farras-b13-b14-native.tar.gz.b64":"ac621d8f649a1562fd6c6357cb8a17e03e325f70","farras-b15-b16-native.tar.gz.b64":"c6367ec56ac0b440337016d28d49b2a92c0dd0e0","farras-b17-b18-native.tar.gz.b64":"2a684686e1a46a54d5f440dab7b28139a4800fbf","farras-b19-b20-native.tar.gz.b64":"43f90f6dfabe41f3a7c6fcef5f8996e485b6c478","farras-b21-b22-native.tar.gz.b64":"38e00fa0b7a4a5b05be6925384d9bc9ba546b02c","remaining-b01-b02-native.tar.gz.b64":"f77d08bc353859574704b958f4eb7479f8d9d4f7","remaining-b03-b04-native.tar.gz.b64":"e0ab53917e98648c0c87715f5d0e252ed6cb1129","remaining-b05-b06-native.tar.gz.b64":"0482bce844383e88559d6d6d0b14e78a224446b1","remaining-b07-b08-native.tar.gz.b64":"334046df9faecd910028e34e12a2d542c272dbcc","remaining-b09-b10-native.tar.gz.b64":"af413e644667d7a6b93250d151ab8d4fe82f0a86","remaining-b11-b12-native.tar.gz.b64":"f1da834a6e27f87ab8d76b816c4e205334940068","remaining-b13-b14-native.tar.gz.b64":"54b336027e022607e2ef90744b2c76ea1c65015d","remaining-b15-b16-native.tar.gz.b64":"c7a99a1a41e5e7d16d439b4c09259646c06776b4","remaining-b17-b18-native.tar.gz.b64":"57d18003e886b79207616eee9bd1bb3a2b406216","remaining-b19-b20-native.tar.gz.b64":"593fc377ecdb7d38aa8519d6cf827ba1c3ec14eb","priority23-native.tar.gz.b64":"e4ebad7c8740c3b0c1d77356e9a8aa83012f401a","recovery-b23-ledger-native.tar.gz.b64":"eb3315aebb6aa3edb3fbcbdc7031b5aff8524e1d","recovery-b24-resolved-holds.tar.gz.b64":"38e89def129851f813c347def41313fa1ffc4bda","recovery-b25-prose-colleague-comparison.tar.gz.b64":"d51a8382a29dacaa24f888d7ca93f6ae54760e4b","recovery-b26-style-refinement-final-coverage.tar.gz.b64":"b7dd636cd46a9b526b18a33972cb67a0c5acdcf5"}
data={'initial':[x['name'] for x in initial],'extra':[x['name'] for x in extra],'selections':selections,'archives':{k:blob(v).decode() for k,v in archive_shas.items()}}
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from xml.sax.saxutils import escape
import re,json,hashlib,html,copy
D=Path('centralized-w08-11');src=base_path;out=io.BytesIO()
sha=lambda b:hashlib.sha256(b).hexdigest();sh=lambda s:sha(s.encode())
inputs=[json.loads(data['selections'][p]) for p in sorted(data['initial']) if 'b04' not in p]
assert all(i['base_sha256']==sha(src.read_bytes()) for i in inputs)
rows={r['paraId']:r for i in inputs for r in i['rows']};assert len(rows)==228
oldkeys=set(rows)
extra=[json.loads(data['selections'][p]) for p in sorted(data['extra']) if 'native' in p]
assert all(i['base_sha256']==sha(src.read_bytes()) for i in extra)
extra_rows={r['paraId']:r for i in extra for r in i['rows']}
assert len(extra_rows)==262
supplement=json.loads(data['selections']['w10-b08-w11-b04-v2-source-locks-supplement.json'])
for v in supplement['rows']:
 r=extra_rows[v['paraId']]
 assert r['old_sha256']==v['old_sha256']
 if any(not isinstance(z,dict) for z in r['source_locks']):
  assert set(r['source_locks'])==set(z['anchor'] for z in v['source_locks'])
  r['source_locks']=v['source_locks']
source_format_holds=[k for k,r in extra_rows.items() if any(not isinstance(v,dict) for v in r['source_locks'])]
rows.update({k:r for k,r in extra_rows.items() if k not in source_format_holds}); assert len(rows)==486 and not source_format_holds
q13sup=json.loads(data['selections']['w10-w11-q13-source-locks.json']);q13lock={v['anchor']:v for v in q13sup['source_locks']}
for a in q13sup['assignments']:
 if a.get('paraId') in rows:
  rows[a['paraId']]['source_locks'] += [q13lock[k] for k in a['anchors'] if k not in {z['anchor'] for z in rows[a['paraId']]['source_locks']}]

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
supp=json.loads(data['selections']['w11-b02-additional-source-locks.json']);sl={x['anchor']:x for x in supp['source_locks']}
for a in supp['assignment']:
 if a['paraId'] in rows:
  rows[a['paraId']]['source_locks'] += [sl[k] for k in a['anchors'] if k not in {z['anchor'] for z in rows[a['paraId']]['source_locks']}]
locks={x['anchor'] for r in rows.values() for x in r['source_locks']}|{'60E61715'}
PAT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
with ZipFile(src) as z:
 x=z.read('word/document.xml');root=E.fromstring(x);paras={p.get(A):p for p in root.iter(W+'p') if p.get(A) in set(rows)|locks}
 text=lambda p:''.join(t.text or '' for t in p.iter(W+'t'))
 q13=text(paras['60E61715']);assert 'العرض هو موجود قائم بموضوع' in q13
 rows['0DF0F767']['source_locks'].append({'anchor':'60E61715','text':q13,'sha256':sh(q13)})
 changes={};holds=[];styleless=[];geometry={}
 for k,r in rows.items():
  p=paras[k];t=text(p)
  if t!=r['old'] or sh(t)!=r['old_sha256']:holds.append({'id':k,'reason':'original text difference'});continue
  if any(v['anchor'] not in paras or sh(text(paras[v['anchor']]))!=v['sha256'] for v in r['source_locks']):holds.append({'id':k,'reason':'source different'});continue
  if (r['footnote_ids'] and k not in {'76E90121','76E90141'}) or r['omml_count']:holds.append({'id':k,'reason':'protected content'});continue
  wt=list(p.iter(W+'t'));ss=[a.text or '' for a in wt];non=[i for i,s in enumerate(ss) if s]
  styles=[E.tostring(wt[i].getparent().find(W+'rPr')) if wt[i].getparent().find(W+'rPr') is not None else b'' for i in non]
  if k in {'76E90121','76E90141'}:
   assert len(ss)==1 and [t.get(W+'id') for t in p.iter(W+'footnoteReference')]==r['footnote_ids'],k
   ns=[r['new']]
  elif k in {'70A9E372','5253E40E'}:
   # Native Arabic formatting identical; only font hint, lang attribute order
   # and Latin bold on a whitespace differ. Keep all runs and preserve ref role.
   if k=='70A9E372':
    assert len(ss)==4 and r['new'].endswith('.')
    ns=[r['new'][:-1],'','','.']
   else:
    assert len(ss)==12
    pre,ref=r['new'].split('(الوصل')
    ns=[pre,'(الوصل',' ','٥','، ت٢*).']+['']*7
  elif len(set(styles))==1:
   ns=[r['new'] if i==non[0] else '' if i in non else s for i,s in enumerate(ss)]
  elif k in {'2EB4CA99','68CD2D2A','224A9F71'}:
   h,t=r['new'].rsplit('الباب الأول، ',1);assert len(ss)==3;ns=[h,'الباب الأول، ',t]
  elif k=='3C12A35C':
   h,t=r['new'].rsplit(' (القضية ٠، ',1);assert len(ss)==3;ns=[h,' (القضية ٠، ',t]
  elif k=='64188266':
   r['new']='اعتراض س. يصدق الحمل الأوّليّ مع الخصوصيّة. الجواب. مناط الحمل الأوّليّ الاتحاد في الجهة المفهوميّة (ت5)، وقد حفظ الحدّ مع انتفاء الانطباق الخارجيّ (القضيّة ١٥، الخطوة ٨). وفي الجهة العينيّة ثبت صدق الحمل الشائع على فردين مع حفظ تشخّص كلّ منهما (القضيّة ١١، الخطوة ٣٠). فلو كانت خصوصيّة الفرد مانعة لكلّ صدق كلّيّ لانتفى في هذا الشاهد ما ثبت فيه من صدق الحمل.'
   head,mid,tail=r['new'].split('الجهة ');assert len(ss)==7 and head.endswith(' ')
   ns=[head[:-1],'',' ','الجهة ',mid,'الجهة ',tail]
  else:
   holds.append({'id':k,'reason':'distinct native styled runs require hand mapping','old_slots':ss,'new':r['new']});continue
  assert ''.join(ns)==r['new']
  tr=next((a for a in p.iterancestors() if a.tag==W+'tr'),None)
  if tr is not None:
   geometry[k]={'cells':len(tr.findall(W+'tc')),'row_sha256':sha(E.tostring(tr.find(W+'trPr'))) if tr.find(W+'trPr') is not None else None,'cell_props_sha256':[sha(E.tostring(c.find(W+'tcPr'))) if c.find(W+'tcPr') is not None else None for c in tr.findall(W+'tc')]}
  changes[k]=(ss,ns,r)
 targets=b'|'.join(k.encode() for k in changes)
 P=re.compile(rb'<w:p\b[^>]*w14:paraId="('+targets+rb')"[^>]*>.*?</w:p>',re.S)
 matches=list(P.finditer(x));assert len(matches)==len(changes) and len({m[1] for m in matches})==len(changes)
 edits=[];parts=[];last=0
 for m in matches:
  k=m[1].decode();ss,ns,r=changes[k];raw=m.group()
  rawslots=[html.unescape((a[2] or b'').decode()) for a in re.finditer(PAT,raw,re.S)];assert rawslots==ss,(k,rawslots,ss)
  it=iter(ns)
  def sub(a):
   val=next(it);old=html.unescape((a[2] or b'').decode())
   if val==old:return a.group()
   if a[4]:assert not val;return a.group()
   return a[1]+escape(val).encode()+a[3]
  new=re.sub(PAT,sub,raw,flags=re.S);assert ''.join(html.unescape((a[2] or b'').decode()) for a in re.finditer(PAT,new,re.S))==r['new']
  parts.append(x[last:m.start()]);parts.append(new);edits.append((raw,new,k));last=m.end()
 parts.append(x[last:]);y=b''.join(parts)
 back=[];last=0
 for m,(old,new,k) in zip(P.finditer(y),edits):assert m.group()==new and m[1].decode()==k;back.extend([y[last:m.start()],old]);last=m.end()
 back.append(y[last:]);assert b''.join(back)==x
 with ZipFile(out,'w') as w:
  w.comment=z.comment
  for i in z.infolist():w.writestr(copy.copy(i),y if i.filename=='word/document.xml' else z.read(i.filename))
 with ZipFile(out) as w:
  assert w.namelist()==z.namelist() and all(w.read(i)==z.read(i) for i in z.namelist() if i!='word/document.xml') and w.testzip() is None
  after=E.fromstring(w.read('word/document.xml'));actual={p.get(A):p for p in after.iter(W+'p') if p.get(A) in changes}
  for k in changes:assert text(actual[k])==changes[k][2]['new']
 report={'source_sha256':sha(src.read_bytes()),'candidate_sha256':sha(out.getvalue()),'selected':len(rows),'changed':len(edits),'anchors':[k for _,_,k in edits],'style_or_source_holds':holds,'source_format_holds':source_format_holds,'geometry_rows_preserved':geometry,'inverse_document_xml_exact':True,'all_other_parts_exact':True,'status':'pilot only; not authorized release. Geometry unchanged, visual check still required. Four repeated shared m2 updated from v2; old 228 retained apart from explicit replacements.'}
 assert report['candidate_sha256']=='2831fcbbc5221b4a8e54f2416ee55dc5feb64e8a23fc4c1da510e87705aa19ed'
 print('Selected',len(rows),'applied',len(edits),'holds',[(r['id'],r['reason']) for r in holds],'SHA',report['candidate_sha256'],flush=True)



# Generic replay: use actual prior archived report slots and compare each raw paragraph and entire zip SHA.
import io,tarfile,base64,re,hashlib,html,copy,json
from xml.sax.saxutils import escape
from zipfile import ZipFile
sha=lambda b:hashlib.sha256(b).hexdigest()
PAT=rb'(<w:t(?:\s[^>]*?)?(?<!/)>)(.*?)(</w:t>)|(<w:t(?:\s[^>]*?)?\s*/>)'
def slots(b):return [html.unescape((m[2]or b'').decode()) for m in re.finditer(PAT,b,re.S)]
def replay(cur,r):
 assert sha(cur)==r['base_sha256'],(sha(cur),r['base_sha256'])
 with ZipFile(io.BytesIO(cur)) as z:
  x=z.read('word/document.xml');assert sha(x)==r['xml_before']
  edits={e['id']:e for e in r['edits']};P=re.compile(rb'<w:p\b[^>]*w14:paraId="('+b'|'.join(k.encode()for k in edits)+rb')"[^>]*>.*?</w:p>',re.S)
  seen={}
  def repl(m):
   k=m[1].decode();e=edits[k];raw=m.group();assert sha(raw)==e['old_xml_sha256'],k;assert slots(raw)==e['old_slots'],k
   it=iter(e['new_slots'])
   def sub(a):
    val=next(it);old=html.unescape((a[2]or b'').decode())
    if val==old:return a.group()
    assert not a[4],(k,val)
    return a[1]+escape(val).encode()+a[3]
   new=re.sub(PAT,sub,raw,flags=re.S);assert sha(new)==e['new_xml_sha256'],k;assert slots(new)==e['new_slots'],k;seen[k]=raw;return new
  y=P.sub(repl,x);assert len(seen)==len(edits);assert sha(y)==r['xml_after'];assert P.sub(lambda m:seen[m[1].decode()],y)==x
  mem=io.BytesIO()
  with ZipFile(mem,'w') as w:
   w.comment=z.comment
   for item in z.infolist():w.writestr(copy.copy(item),y if item.filename=='word/document.xml' else z.read(item.filename))
  res=mem.getvalue();assert sha(res)==r['candidate_sha256'],(sha(res),r['candidate_sha256'])
  return res
archives={}
for name,b64 in data['archives'].items():
 t=tarfile.open(fileobj=io.BytesIO(base64.b64decode(b64)))
 members=[x for x in t.getnames() if x.endswith('-pilot.report.json') or re.fullmatch(r'native-style-b2[3456]-report.json',x)]
 assert len(members)==1,(name,members)
 archives[name]=json.load(t.extractfile(members[0]))
cur=out.getvalue();used=[]
while len(used)<len(archives):
 hits=[(name,r)for name,r in archives.items() if name not in used and r['base_sha256']==sha(cur)]
 assert len(hits)==1,(sha(cur),hits)
 name,r=hits[0];cur=replay(cur,r);used.append(name);print(name,r['changed'],sha(cur),flush=True)
assert sha(cur)=='8de5f3c9176135ab85339e3b7cc06b8186cbcd83247bfe4754784a15400a9de9'
print('ALL RECONSTRUCTED IN MEMORY',len(used),sha(cur),flush=True)

# Archive exact recovered native and persist chain ledger. Further local drafts remain nonfinal.
outdir.mkdir(parents=True,exist_ok=True)
(outdir/'native-style-b26.docx').write_bytes(cur)
(outdir/'recovery-chain.json').write_text(json.dumps([{'name':n,'base_sha256':archives[n]['base_sha256'],'candidate_sha256':archives[n]['candidate_sha256'],'changed':len(archives[n]['edits']),'xml_before':archives[n]['xml_before'],'xml_after':archives[n]['xml_after']} for n in used],indent=2))
# Preserve exact source local drafts and builders for explicit review of overlaps.
for name,git in {
 'W10-builder.py':'9c5a15e877c2bbc8c16f3625eb8ca3ec0470d381',
 'W10-draft.tsv':'f1b65574838d78d299d7f9d8f999e102397a1bed',
 'W11-prefix-builder.py':'9f184c23976a2a1c60dfcb515636d1afa564e97e',
 'W11-prefix-draft.tsv':'63b01278f527f4747b232684e27cad883ecea136',
 'W11-m2-definition-draft.tsv':'8e12291a7a33261bbaf35a3eeced74581150295c',
 'shared-root-audit.md':'4e83278f9f6721fa3475900e48a159f6ed09ff17'
}.items():(outdir/name).write_bytes(blob(git))
