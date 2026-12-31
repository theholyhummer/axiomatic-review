import hashlib,json
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
p=Path('recovery/GEN80/restore/D2-current/01-D2-CURRENT-GEN81.docx');out=Path('recovery/GEN80/d2-m8-dung-independent');sha=lambda b:hashlib.sha256(b).hexdigest()
base=sha(p.read_bytes());assert base=='e861517e2127a4eb530017039e3703a6e172e8ffd8b38f2de0c980a972f149e8'
ns={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml','m':'http://schemas.openxmlformats.org/officeDocument/2006/math'}
ids='D1B40009 6FC91006 6FC91207 77A20003 77A20004 77A20005 D2A00300 D2A00301 76D00A10 76D00A12 76D00A13 76D00A14 1B91B921 33FEA969 7001088A 5AD9F118 7603143C 6F2C4A63 3F6D41FF 20C9E1CD 1155DA81 6FC8B006 39EA5054 6927A812 7276E813 0776BF8C 70536712 4775FAF3 76E3000C 76E3000D 76E3000E 76E30028 76E30048 76E3004C 76E30054 76E30056 76EB1021 D1A4001A D1A4001B D1A4001C D1A4001D D1A4001E D1A40020 D1A4001F 5516B932 0F15FF4D 6206D302 0354A4B9 613FF67E 49BF1F26 5439D8D1 4C644FEE 7AB1931A 74508D1A 71500005 0B4C26E2 55320506 7AF79643 1B420F26 504BE6E4 0AE59A9D 540532B2 2A3AF1C2 65186C93 750A203C 749ED454 6D473749 71500014 7562D035 2FE205C5 5CE9C37D 0EFD8355 7CA6D1D7 63CB8F66 6FC8D004 6FC8D005 6FC8D006 6FC8D007 6FC8D008 263CE389 08F1C74E 54C28BCD 467A0CF7 6F31F755 6AEA5F0E'.split()
with ZipFile(p) as z:
 assert z.testzip() is None
 r=E.fromstring(z.read('word/document.xml'));ps=r.xpath('.//w:p',namespaces=ns);ix={q.get('{'+ns['w14']+'}paraId'):(i,q) for i,q in enumerate(ps) if q.get('{'+ns['w14']+'}paraId')};locks=[]
 for a in ids:
  i,q=ix[a];t=''.join(q.xpath('.//w:t/text()|.//m:t/text()',namespaces=ns));locks.append({'anchor':a,'index':i,'text':t,'text_sha256':sha(t.encode())})
(out/'actual-source-locks.json').write_text(json.dumps({'word_sha256':base,'native_count':len(ps),'locks':locks},ensure_ascii=False,indent=2));print('locks',len(locks),sha((out/'actual-source-locks.json').read_bytes()))
