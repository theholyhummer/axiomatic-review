"""Deterministic grayscale square crops of verified historical portrait source files; no generated images."""
from PIL import Image
from pathlib import Path
p=Path(__file__).parent/'portraits'
for f in p.glob('*-original.jpg'):
 k=f.name.split('-original')[0];im=Image.open(f).convert('L');w,h=im.size
 if k=='averroes':
  x=int(w*.14);y=int(h*.12);side=int(w*.72);im=im.crop((x,y,x+side,y+side))
 else:
  side=min(w,h);x=(w-side)//2;y=int((h-side)*.18);im=im.crop((x,y,x+side,y+side))
 im=im.resize((650,650),Image.Resampling.LANCZOS);im.save(p/(k+'-mono.jpg'),quality=94)
