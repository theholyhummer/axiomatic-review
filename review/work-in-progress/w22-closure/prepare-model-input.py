import json,pathlib
D=pathlib.Path('w22-recovery');x=json.load(open(D/'model-input.json'));a=[r for r in x if r['version']=='actual_candidate'];d=json.load(open(D/'proof-local-delta.json'))
a += [{'anchor':r['id'],'version':'independent_draft1','text':r['draft1']} for r in d]+[{'anchor':r['id'],'version':'before_local_repair','text':r['base_candidate']} for r in d];(D/'model-priority-input.json').write_text(json.dumps(a,ensure_ascii=False,indent=1))
for i in range(0,len(a),100):(D/f'model-input-{i//100:02d}.json').write_text(json.dumps(a[i:i+100],ensure_ascii=False,indent=1))
