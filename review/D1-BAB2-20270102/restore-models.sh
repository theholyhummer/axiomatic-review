#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
fetch() {
 local name="$1" repo="$2" rev="$3" hash="$4"; shift 4
 mkdir -p "models/$name"
 for f in "$@"; do
   curl -fLsS --retry 2 --connect-timeout 20 --max-time 1200 "https://huggingface.co/$repo/resolve/$rev/$f" -o "models/$name/$f.part"
   mv "models/$name/$f.part" "models/$name/$f"
 done
 echo "$hash  models/$name/model.safetensors" | sha256sum -c
}
fetch farras Rashidbm/farras-xlmr-arabic-ai-detector 6d42980a1da9d879b195d35e55d44e671404176b 288da0366ba34462ab1cf0cbbfc9b2ebf628edb0768de6f5e189771c831d8c2b config.json tokenizer.json tokenizer_config.json model.safetensors &
p1=$!
fetch arabert nawaf11570/arabic-ai-arabert c6378eec16e00ff496765a08edeed27e0f030aab 09b9c696070c49b0ee6364228d26f3d81aa5481a0bb1754f1710d541200f94a8 config.json tokenizer.json tokenizer_config.json special_tokens_map.json vocab.txt model.safetensors &
p2=$!
wait "$p1"; wait "$p2"
