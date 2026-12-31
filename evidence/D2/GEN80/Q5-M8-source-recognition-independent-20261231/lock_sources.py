import hashlib,json
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
p=Path('recovery/GEN80/restore/D2-current/01-D2-CURRENT-GEN81.docx');out=Path('recovery/GEN80/d2-m8-source-recognition-independent');sha=lambda b:hashlib.sha256(b).hexdigest()
base=sha(p.read_bytes());assert base=='e861517e2127a4eb530017039e3703a6e172e8ffd8b38f2de0c980a972f149e8'
ns={'w':'http://schemas.openxmlformats.org/wordprocessingml/2006/main','w14':'http://schemas.microsoft.com/office/word/2010/wordml','m':'http://schemas.openxmlformats.org/officeDocument/2006/math'}
ids='D1B40009 6FC91006 6FC91206 77A20003 77A20004 D2A00300 D2A00301 76D00A10 76D00A12 76D00A13 76D00A14 1B91B921 33FEA969 20C9E1CD 5AD9F118 7603143C 6F2C4A63 3F6D41FF 490A048A 76483EE4 58890976 56CAE37A 1155DA81 6FC8B006 39EA5054 494BDE5D 28061346 0C1E397A 7E8FB703 6A6CE90B 77B1F6C2 13312D8F 60AD85F6 7BF9255A 131B8B63 D2A20101 D2A20102 D2A20103 D2A20104 D2A20105 3C013542 09C4EC4B 299C9084 7660DBFC 33414861 08F4A7BB 51F1D756 35229A96 57DE180A 7E4D0A93 6C9BAC86 2B368C17 66A90820 7481FDDD 08C8512D 4C3C97A9 6E2796E9 37BFAE9E 10490CE5 20F532B3 0F0F8586 618223CB 4821ACFA 7304BCB2 17C7EB75 7A1F8F36 012A874C 05F873E0 19798A1C 23348160 457E38CF 5464D56E 114AD67C 76E30006 76E30007 76E3000C 76E3000D 76E3000E 76E30013 76E30014 76E30015 76E30017 76E30019 76E3001C 76E3001E 76E3001F 76E30021 76E30023 76E30024 76E30025 76E30026 76E30027 76E30028 76E30048 76E30049 76E3004B 76E3004C 76E3004F 76E30050 76E30051 76E30052 76E30053 76E30054 76E30055 76E30056 76E30058 D1A4001A D1A4001B D1A4001C D1A4001D D1A4001E D1A40020 D1A4001F 76EB1021 6C0E0242 6C0E0243 5516B932 63CB8F66 794C3C28 0F15FF4D 6206D302 0354A4B9 613FF67E 49BF1F26 5439D8D1 6591FAB6 1457DB00 74508D1A 1E5334E7 0B4C26E2 55320506 7AF79643 074C7570 1B420F26 504BE6E4 0AE59A9D 25692E16 2BC8E66F 553D066A 540532B2 2A3AF1C2 325967A2 781CF254 098965BF 65186C93 750A203C'.split()
with ZipFile(p) as z:
 assert z.testzip() is None
 r=E.fromstring(z.read('word/document.xml'));ps=r.xpath('.//w:p',namespaces=ns);ix={q.get('{'+ns['w14']+'}paraId'):(i,q) for i,q in enumerate(ps) if q.get('{'+ns['w14']+'}paraId')};locks=[]
 assert len(ps)==58081
 for a,b in [(3290,3399),(7602,7675)]:
  ids+= [q.get('{'+ns['w14']+'}paraId') for q in ps[a:b] if q.get('{'+ns['w14']+'}paraId') and ''.join(q.xpath('.//w:t/text()|.//m:t/text()',namespaces=ns))]
 assert len(ids)==len(set(ids))
 for a in ids:
  i,q=ix[a];t=''.join(q.xpath('.//w:t/text()|.//m:t/text()',namespaces=ns));locks.append({'anchor':a,'index':i,'text':t,'text_sha256':sha(t.encode())})
(out/'actual-source-locks.json').write_text(json.dumps({'word_sha256':base,'native_count':len(ps),'locks':locks},ensure_ascii=False,indent=2));print('locks',len(locks),sha((out/'actual-source-locks.json').read_bytes()))
