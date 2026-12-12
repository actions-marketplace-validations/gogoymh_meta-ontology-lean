"""Scores AI-proposed class equivalences against the OAEI reference, then applies the logic filter.
Usage: python -I score_ai.py <data_dir> <ai_dir>
"""
import sys, os, io, json, re, contextlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
DATA, AI = sys.argv[1], sys.argv[2]
sys.argv = [sys.argv[0], DATA, os.path.join(HERE, "results.json")]
with contextlib.redirect_stdout(io.StringIO()):
    import analyze as A

def loc(x):
    return re.split(r"[#/]", str(x))[-1]

T = dict(tp=0, pred=0, ref=0, wrong=0, wrong_unsat=0, wrong_any=0, true_any=0, true_unsat=0, unknown=0)
for fn in sorted(os.listdir(AI)):
    if not fn.endswith(".json") or os.path.getsize(os.path.join(AI, fn)) > 500_000:
        continue
    a, b = fn[:-5].split("-")
    o1, o2 = A.C[A.key[a.lower()]], A.C[A.key[b.lower()]]
    n1 = {loc(c): c for c in o1.classes}
    n2 = {loc(c): c for c in o2.classes}
    cells = A.read_alignment(f"{DATA}/oaei/ref/{fn[:-5]}.rdf")
    ref = {(x, y) for x, y, _ in cells if x in o1.classes and y in o2.classes}
    pred, unknown = set(), 0
    for row in json.load(open(os.path.join(AI, fn))):
        x, y = n1.get(str(row.get("a"))), n2.get(str(row.get("b")))
        if x is None or y is None:
            unknown += 1
            continue
        pred.add((x, y))
    tp = pred & ref
    wrong = sorted(pred - ref)
    missed = sorted(ref - pred)
    T["tp"] += len(tp); T["pred"] += len(pred); T["ref"] += len(ref); T["unknown"] += unknown
    T["wrong"] += len(wrong)
    print(f"\n=== {fn[:-5]}: proposed {len(pred)}, correct {len(tp)}, reference {len(ref)}, "
          f"precision {len(tp)/len(pred):.2f}, recall {len(tp)/len(ref):.2f}, unknown names {unknown}")
    for m in sorted(pred):
        rest = [c for c in pred if c != m]
        bv = A.violations(o1, o2, rest, [])
        v = A.violations(o1, o2, rest + [m], [])
        u, s = bool(v[0] - bv[0]), bool(v[1] - bv[1])
        if m in ref:
            T["true_any"] += (u or s); T["true_unsat"] += u
        else:
            T["wrong_any"] += (u or s); T["wrong_unsat"] += u
            print(f"   WRONG  {loc(m[0])} = {loc(m[1])}   logic: {'unsat ' if u else ''}{'new-rule' if s else ''}{'' if (u or s) else 'passes'}")
    for m in missed:
        print(f"   MISSED {loc(m[0])} = {loc(m[1])}")

p = T["tp"] / T["pred"]; r = T["tp"] / T["ref"]
print("\nTOTAL", json.dumps(T))
print(f"precision {p:.3f} recall {r:.3f} f1 {2*p*r/(p+r):.3f}")
print(f"wrong AI mappings caught by logic: {T['wrong_any']}/{T['wrong']} (by unsatisfiable class alone: {T['wrong_unsat']})")
print(f"correct AI mappings flagged by logic: {T['true_any']}/{T['tp']} (by unsatisfiable class alone: {T['true_unsat']})")
