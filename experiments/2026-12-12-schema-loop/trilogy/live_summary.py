"""Summarizes the three recorded runs (gold s0, draft s0, draft s1) against the gold schemas.
Usage: python live_summary.py <folder with the gold schemas> <folder with live-*.json>"""
import json, sys, os
GOLD=sys.argv[1]; base=sys.argv[2]
gold={r['domain']: r for r in json.load(open(base+'/live-gold-s0.json'))}
tot={'calls':0,'theorems':0,'held':0,'proved':0}
agg={}
for f in ('live-gold-s0.json','live-draft-s0.json','live-draft-s1.json'):
    rows=json.load(open(base+'/'+f))
    for r in rows:
        gs=json.load(open(f"{GOLD}/{r['domain']}.json"))
        g={x['name']:(x['source'],x['target']) for x in gs['relation_types']}
        first, last = r['rounds'][0], r['rounds'][-1]
        good=bad=0; reps=[]
        for rd in r['rounds']:
            for c in rd['repairs']:
                want=g[c['relation']][0 if c['end']=='source' else 1]
                ok = c['to']==want
                good+=ok; bad+=(not ok); reps.append((c['relation'],c['end'],c['from'],c['to'],'ok' if ok else f'WRONG(gold {want})'))
            tot['calls']+=6; tot['theorems']+=rd['lean']['theorems']; tot['held']+=rd['lean']['held_schema_violations']; tot['proved']+=rd['lean']['facts_proved_against_schema']
            assert rd['lean']['kernel_checked'] in (True, None), rd['lean']['kernel_checked']
        key=(r['arm'], r['seed'])
        a=agg.setdefault(key, {'t0':[0,0,0],'t1':[0,0,0],'w0':0,'w1':0,'good':0,'bad':0,'seeded':0})
        for k,rd in (('t0',first),('t1',last)):
            a[k][0]+=rd['relations']['correct']; a[k][1]+=rd['relations']['found']; a[k][2]+=rd['relations']['gold']
        a['w0']+=first['wrong_relation_ends']; a['w1']+=r['wrong_relation_ends_final']; a['good']+=good; a['bad']+=bad; a['seeded']+=len(r['seeded_wrong_rules'])
        print(f"{r['arm']:5s} s{r['seed']} {r['domain']:9s} rounds {len(r['rounds'])} | wrong ends {first['wrong_relation_ends']} -> {r['wrong_relation_ends_final']} | rel F1 {first['relations']['f1']:.3f} -> {last['relations']['f1']:.3f} (P {first['relations']['precision']:.2f}->{last['relations']['precision']:.2f}, R {first['relations']['recall']:.2f}->{last['relations']['recall']:.2f}) | ent F1 {first['entities']['f1']:.3f} -> {last['entities']['f1']:.3f} | seeded {[ (s['relation'], s['op']) for s in r['seeded_wrong_rules']]} | repairs {reps}")
f1=lambda t: round(2*t[0]/(t[1]+t[2]),3)
for k,a in agg.items():
    print(k, 'micro rel F1', f1(a['t0']), '->', f1(a['t1']), '| correct/found/gold', a['t0'], '->', a['t1'], '| wrong ends', a['w0'], '->', a['w1'], '| seeded rules', a['seeded'], '| repairs right', a['good'], 'wrong', a['bad'])
print(tot)
