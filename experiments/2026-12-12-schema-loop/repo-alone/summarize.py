import json, collections, sys
rows=json.load(open(sys.argv[1]))
done=[r for r in rows if 'blind' in r]
print('ontologies', len({r['ontology'] for r in done}), 'runs', len(done), 'skipped', sorted({r['ontology'] for r in rows if 'blind' not in r}))
kinds=collections.Counter(w['kind'] for r in done for w in r['wrong_rules'])
gate=collections.Counter(k for r in done for k in r['gate']['removed_wrong_kinds'])
blind=collections.Counter(k for r in done for k in r['blind']['removed_wrong_kinds'])
print('wrong rules by kind', dict(kinds)); print('gate caught by kind', dict(gate)); print('blind removed wrong by kind', dict(blind))
tot=sum(kinds.values())
print('gate: caught', sum(gate.values()), 'of', tot, '| right rules removed', sum(r['gate']['removed_right'] for r in done))
print('blind: wrong removed', sum(blind.values()), 'right removed', sum(r['blind']['removed_right'] for r in done), 'stuck', sum(r['blind']['stuck'] for r in done))
print('kernel proofs gate', sum(r['gate']['kernel_proofs'] for r in done), 'rounds gate', sum(r['gate']['rounds'] for r in done), 'rounds with a finding below kernel level', sum(1 for r in done for p in ('gate','blind') for t in r[p]['trace'] if t.get('all_kernel') is False))
print('runs where wrong rules made something empty', sum(1 for r in done if r['new_empty_after_wrong_rules']>0))
per=collections.defaultdict(lambda:[0,0,0,0,0])
for r in done:
    p=per[r['ontology']]; p[0]+=len(r['wrong_rules']); p[1]+=r['gate']['removed_wrong']; p[2]+=r['blind']['removed_wrong']; p[3]+=r['blind']['removed_right']; p[4]=r['classes']
for k,v in sorted(per.items(), key=lambda kv:-kv[1][1]): print(f'{k:22s} classes {v[4]:4d} wrong {v[0]:3d} gate caught {v[1]:3d} | blind wrong out {v[2]:3d} right out {v[3]:3d}')
