#!/usr/bin/env python3
"""Compare scoped detector audits by aggregate model and candidate metrics."""
from __future__ import annotations
import argparse,json,statistics
from pathlib import Path

def rows(d):
    return [x for x in d.get('paragraphs_detail',[]) if x.get('ensemble_mean_ai_probability') is not None]

def model_means(rs):
    vals={}
    for r in rs:
        for m,v in r.get('models',{}).items():
            s=v.get('mean_ai_probability')
            if s is not None: vals.setdefault(m,[]).append(s)
    return {m:statistics.mean(x) for m,x in vals.items() if x}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--before',type=Path,required=True)
    ap.add_argument('--after',type=Path,required=True)
    ap.add_argument('--report',type=Path,required=True)
    ap.add_argument('--max-model-mean-regression',type=float,default=0.01)
    ap.add_argument('--require-candidate-nonincreasing',action='store_true')
    a=ap.parse_args()
    b=json.loads(a.before.read_text(encoding='utf-8')); c=json.loads(a.after.read_text(encoding='utf-8'))
    br=rows(b); ar=rows(c)
    bm=model_means(br); am=model_means(ar)
    models=sorted(set(bm)&set(am))
    md={m:am[m]-bm[m] for m in models}
    be=statistics.mean(x['ensemble_mean_ai_probability'] for x in br) if br else None
    ae=statistics.mean(x['ensemble_mean_ai_probability'] for x in ar) if ar else None
    failures=[]
    if be is None or ae is None: failures.append('missing_ensemble_scores')
    elif ae>be: failures.append('ensemble_mean_regressed')
    for m,d in md.items():
        if d>a.max_model_mean_regression: failures.append('model_mean_regression:'+m)
    if a.require_candidate_nonincreasing and c.get('review_candidate_count',0)>b.get('review_candidate_count',0):
        failures.append('candidate_count_regressed')
    byb={x.get('para_id'):x for x in br}; bya={x.get('para_id'):x for x in ar}
    common=set(byb)&set(bya); individual=[]
    for pid in common:
        d=bya[pid]['ensemble_mean_ai_probability']-byb[pid]['ensemble_mean_ai_probability']
        if abs(d)>=0.05:
            individual.append({'para_id':pid,'delta_after_minus_before':round(d,6),
                               'before':byb[pid]['ensemble_mean_ai_probability'],
                               'after':bya[pid]['ensemble_mean_ai_probability']})
    individual.sort(key=lambda x:x['delta_after_minus_before'],reverse=True)
    result={'status':'verified' if not failures else 'rejected',
            'before_candidates':b.get('review_candidate_count'),'after_candidates':c.get('review_candidate_count'),
            'before_ensemble_mean':be,'after_ensemble_mean':ae,
            'ensemble_drop':(be-ae) if be is not None and ae is not None else None,
            'model_mean_deltas_after_minus_before':md,'failures':failures,
            'material_individual_deltas':individual}
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
    raise SystemExit(0 if not failures else 2)

if __name__=='__main__':
    main()
