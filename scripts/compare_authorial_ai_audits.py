#!/usr/bin/env python3
"""Compare real Arabic AI detector scores before/after an authorial prose patch."""
from __future__ import annotations
import argparse,json
from pathlib import Path

def rows(report):
    return {x.get('para_id'):x for x in report.get('paragraphs_detail',[]) if x.get('para_id')}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--before',type=Path,required=True)
    ap.add_argument('--after',type=Path,required=True)
    ap.add_argument('--patches',type=Path,required=True)
    ap.add_argument('--semantic-report',type=Path,required=True)
    ap.add_argument('--report',type=Path,required=True)
    ap.add_argument('--min-drop',type=float,default=0.02)
    ap.add_argument('--max-model-regression',type=float,default=0.015)
    a=ap.parse_args()
    before=json.loads(a.before.read_text(encoding='utf-8'));after=json.loads(a.after.read_text(encoding='utf-8'))
    semantic=json.loads(a.semantic_report.read_text(encoding='utf-8'))
    patches=json.loads(a.patches.read_text(encoding='utf-8'));records=patches['records'] if isinstance(patches,dict) else patches
    b=rows(before);c=rows(after);items=[];all_ok=semantic.get('status')=='verified'
    for p in records:
        pid=p['para_id'];x=b.get(pid);y=c.get(pid)
        failures=[]
        if not x or not y:
            failures.append('paragraph_not_scored')
            items.append({'para_id':pid,'accepted':False,'failures':failures});all_ok=False;continue
        bx=x.get('ensemble_mean_ai_probability');ay=y.get('ensemble_mean_ai_probability')
        if bx is None or ay is None:
            failures.append('ensemble_score_missing')
        models=set(x.get('models',{})) & set(y.get('models',{}))
        deltas={}
        for m in sorted(models):
            bm=x['models'][m]['mean_ai_probability'];am=y['models'][m]['mean_ai_probability']
            delta=am-bm;deltas[m]=round(delta,6)
            if delta>a.max_model_regression:failures.append('model_regression:'+m)
        if bx is not None and ay is not None and (bx-ay)<a.min_drop:
            failures.append('insufficient_ensemble_drop')
        ok=not failures
        all_ok=all_ok and ok
        items.append({'para_id':pid,'genre':p.get('genre','main'),'accepted':ok,
                      'before_ensemble':bx,'after_ensemble':ay,
                      'ensemble_drop':round((bx-ay),6) if bx is not None and ay is not None else None,
                      'model_deltas':deltas,'failures':failures})
    result={'status':'verified' if all_ok else 'rejected','semantic_status':semantic.get('status'),
            'min_drop':a.min_drop,'max_model_regression':a.max_model_regression,'records':items,
            'policy':'accept only semantic-safe rewrites that improve the real two-model detector ensemble without material regression in either detector'}
    a.report.parent.mkdir(parents=True,exist_ok=True);a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
    raise SystemExit(0 if all_ok else 3)

if __name__=='__main__':
    main()
