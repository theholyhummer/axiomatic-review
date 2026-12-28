from pathlib import Path
from hashlib import md5,sha256
from urllib.parse import quote
from concurrent.futures import ThreadPoolExecutor
import subprocess,json
items={
'aristotle':('Aristotle Altemps Inv8575.jpg','Roman marble copy after Lysippos, Palazzo Altemps, Rome, inv. 8575; photograph Jastrow 2006, public domain'),
'avicenna':('Portrait of Avicenna.jpg','André Thevet, Les vrais pourtraits et vies des hommes illustres, Paris 1584, Smithsonian Libraries reproduction, public domain. Retrospective portrait, not contemporary likeness.'),
'descartes':('Frans Hals - Portret van René Descartes.jpg','Portrait traditionally attributed to Frans Hals, 1649, Musée du Louvre, Paris; public domain faithful reproduction'),
'hume':('Allan Ramsay - David Hume, 1711 - 1776. Historian and philosopher - PG 1057 - National Galleries of Scotland.jpg','Allan Ramsay, David Hume, 1766, National Galleries of Scotland, PG 1057; public domain faithful reproduction'),
'averroes':('Averrhoës CIPC0098.jpg','19th-century portrait lithograph, Bibliothèque interuniversitaire de santé, CIPC0098; Licence Ouverte 1.0, modified grayscale. Retrospective representation.'),
'spinoza':('Spinoza.jpg','Anonymous portrait of Benedictus de Spinoza, circa 1665, Herzog August Bibliothek, Wolfenbüttel; public domain faithful reproduction')
}
def go(kv):
 k,(name,desc)=kv;file=name.replace(' ','_');m=md5(file.encode()).hexdigest();url=f'https://upload.wikimedia.org/wikipedia/commons/{m[0]}/{m[:2]}/{quote(file)}'
 p=Path('chapter-work/portraits')/(k+'-original.jpg');subprocess.run(['curl','-L','--fail','--retry','2','--silent','--show-error','-A','Axiomatic manuscript editorial research (public domain portraits)',url,'-o',str(p)],check=True)
 return {'key':k,'filename':name,'description':desc,'source_page':'https://commons.wikimedia.org/wiki/File:'+quote(file),'image_url':url,'sha256':sha256(p.read_bytes()).hexdigest(),'size':p.stat().st_size}
with ThreadPoolExecutor(6)as e:res=list(e.map(go,items.items()))
Path('chapter-work/portraits/manifest.json').write_text(json.dumps(res,ensure_ascii=False,indent=2));print(json.dumps(res,ensure_ascii=False,indent=2))
