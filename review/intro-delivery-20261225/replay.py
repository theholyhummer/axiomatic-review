import sys,json,hashlib,zlib,base64
from pathlib import Path
from copy import deepcopy
from zipfile import ZipFile
H=lambda data:hashlib.sha256(data).hexdigest()
path=Path(sys.argv[1]);patch=json.loads(Path(sys.argv[2]).read_text())
assert H(path.read_bytes())==patch['base_archive_sha']
temp=path.with_suffix('.pending.docx')
updates={entry['name']:entry for entry in patch['changed_entries']}
with ZipFile(path) as src,ZipFile(temp,'w') as dest:
 for info in src.infolist():
  data=src.read(info.filename)
  if info.filename in updates:
   e=updates[info.filename];assert H(data)==e['old_sha']
   data=data[:e['prefix']]+zlib.decompress(base64.b64decode(e['middle_zlib_base64']))+data[-e['suffix']:]
   assert H(data)==e['new_sha']
  dest.writestr(deepcopy(info),data)
with ZipFile(temp) as z:
 assert z.testzip() is None and z.namelist()==list(patch['all_entry_sha256'])
 assert all(H(z.read(name))==sha for name,sha in patch['all_entry_sha256'].items())
temp.replace(path)
print('Verified exact contents of every native DOCX part; archive sha256:',H(path.read_bytes()))
