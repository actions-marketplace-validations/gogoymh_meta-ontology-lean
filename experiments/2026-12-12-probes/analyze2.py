"""Second round of probes. Usage: python -I analyze2.py <data_dir> <out_json>

  A. "names propose, logic filters": name-equal candidates vs the reference alignment,
     before and after a logic filter (coherence only / coherence + conservativity)
  B. rejection rates split by criterion and by how many disjointness rules the pair has
  C. homonyms and synonyms in the reference alignment
  D. who declares what across FOAF / schema.org / DCMI (one-sided vs reciprocated, http vs https)
"""
import sys, os, json, re, random, io, contextlib
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
DATA, OUT = sys.argv[1], sys.argv[2]
sys.argv = [sys.argv[0], DATA, os.path.join(HERE, "results.json")]
with contextlib.redirect_stdout(io.StringIO()):
    import analyze as A          # re-runs round one quietly, gives us the parsed ontologies
from rdflib import OWL, RDFS, URIRef

random.seed(7)
C, key = A.C, A.key
res = {}


def norm(iri):
    local = re.split(r"[#/]", str(iri))[-1]
    return re.sub(r"[^a-z0-9]", "", local.lower())


def diff(o1, o2, base_cb, pb, extra, base_v):
    v = A.violations(o1, o2, list(base_cb) + [extra], pb)
    return bool(v[0] - base_v[0]), bool(v[1] - base_v[1])


tot = Counter()
by_disj = defaultdict(Counter)
homonyms, synonyms = [], []
pair_rows = []
for fn in sorted(os.listdir(f"{DATA}/oaei/ref")):
    a, b = fn[:-4].split("-")
    o1, o2 = C[key[a.lower()]], C[key[b.lower()]]
    cells = A.read_alignment(f"{DATA}/oaei/ref/{fn}")
    ref_c = {(x, y) for x, y, _ in cells if x in o1.classes and y in o2.classes}
    ref_p = [(x, y) for x, y, _ in cells if x in o1.props and y in o2.props]

    # ---- C: homonyms / synonyms
    n2 = defaultdict(list)
    for y in o2.classes:
        n2[norm(y)].append(y)
    cand = {(x, y) for x in o1.classes for y in n2.get(norm(x), ())}
    for (x, y) in sorted(cand - ref_c):
        homonyms.append((fn[:-4], str(x), str(y)))
    for (x, y) in sorted(ref_c):
        if norm(x) != norm(y):
            synonyms.append((fn[:-4], str(x), str(y)))

    # ---- A: names propose, logic filters
    tp = len(cand & ref_c)
    tot["cand"] += len(cand); tot["cand_tp"] += tp; tot["ref"] += len(ref_c)
    keep_coh, keep_all = set(), set()
    for m in cand:
        rest = [c for c in cand if c != m]
        bv = A.violations(o1, o2, rest, [])
        u, s = diff(o1, o2, rest, [], m, bv)
        if not u:
            keep_coh.add(m)
        if not (u or s):
            keep_all.add(m)
    for label, keep in (("coh", keep_coh), ("all", keep_all)):
        tot[f"keep_{label}"] += len(keep)
        tot[f"keep_{label}_tp"] += len(keep & ref_c)

    # ---- B: random wrong maps on top of the full reference, split by criterion
    disj_total = len(o1.disj) + len(o2.disj)
    bucket = "both ontologies have >= 10 disjoint pairs" if min(len(o1.disj), len(o2.disj)) >= 10 else \
             ("one side has < 10 disjoint pairs" if max(len(o1.disj), len(o2.disj)) >= 10
              else "both sides have < 10 disjoint pairs")
    c1, c2 = sorted(o1.classes), sorted(o2.classes)
    bv = A.violations(o1, o2, list(ref_c), ref_p)
    nu = ns = n = 0
    for _ in range(80):
        w = (random.choice(c1), random.choice(c2))
        if w in ref_c:
            continue
        u, s = diff(o1, o2, ref_c, ref_p, w, bv)
        n += 1; nu += u; ns += (u or s)
    by_disj[bucket]["n"] += n; by_disj[bucket]["unsat"] += nu; by_disj[bucket]["any"] += ns
    tot["rand_n"] += n; tot["rand_unsat"] += nu; tot["rand_any"] += ns

    # true mappings, leave one out, split by criterion
    for m in ref_c:
        rest = [c for c in ref_c if c != m]
        bv2 = A.violations(o1, o2, rest, ref_p)
        u, s = diff(o1, o2, rest, ref_p, m, bv2)
        tot["true_n"] += 1; tot["true_unsat"] += u; tot["true_sub_only"] += (s and not u)
    pair_rows.append({"pair": fn[:-4], "disjoint_pairs": disj_total, "bucket": bucket})


def prf(tp, n_pred, n_ref):
    p = tp / n_pred if n_pred else 0
    r = tp / n_ref if n_ref else 0
    return {"precision": round(p, 3), "recall": round(r, 3),
            "f1": round(2 * p * r / (p + r), 3) if p + r else 0, "kept": n_pred, "true_kept": tp}


res["names_propose_logic_filters"] = {
    "name-equal candidates, no filter": prf(tot["cand_tp"], tot["cand"], tot["ref"]),
    "after coherence filter": prf(tot["keep_coh_tp"], tot["keep_coh"], tot["ref"]),
    "after coherence + conservativity filter": prf(tot["keep_all_tp"], tot["keep_all"], tot["ref"]),
}
res["random_wrong_by_criterion"] = {
    "n": tot["rand_n"],
    "rejected_by_new_unsatisfiable_class": round(tot["rand_unsat"] / tot["rand_n"], 3),
    "rejected_by_unsat_or_new_subsumption": round(tot["rand_any"] / tot["rand_n"], 3),
    "by_disjointness": {k: {"n": v["n"], "unsat_rate": round(v["unsat"] / v["n"], 3),
                            "any_rate": round(v["any"] / v["n"], 3)} for k, v in by_disj.items()},
}
res["true_mappings_flagged"] = {
    "n": tot["true_n"],
    "by_new_unsatisfiable_class": tot["true_unsat"],
    "by_new_subsumption_only": tot["true_sub_only"],
}
res["homonyms_same_name_not_in_reference"] = {"count": len(homonyms), "sample": homonyms[:15]}
res["synonyms_reference_with_different_names"] = {
    "count": len(synonyms), "of_reference_class_maps": tot["ref"], "sample": synonyms[:15]}

# ---- D: cross-vocabulary declarations and reciprocity
foaf, sdo, dct = A.ontos["FOAF"].g, A.ontos["schema.org"].g, A.ontos["DCMI Terms"].g
def decl(g, own_prefixes):
    out = set()
    for pred in (OWL.equivalentClass, OWL.equivalentProperty):
        for s, x in g.subject_objects(pred):
            if isinstance(s, URIRef) and isinstance(x, URIRef) and str(s).startswith(own_prefixes) \
                    and not str(x).startswith(own_prefixes):
                out.add((str(s), str(x)))
    return out
d_foaf = decl(foaf, ("http://xmlns.com/foaf/0.1/",))
d_sdo = decl(sdo, ("https://schema.org/", "http://schema.org/"))
d_dct = decl(dct, ("http://purl.org/dc/terms/",))
def canon(u):
    return u.replace("http://schema.org/", "https://schema.org/")
recip = []
for name, d, others in (("FOAF", d_foaf, d_sdo | d_dct), ("DCMI", d_dct, d_foaf | d_sdo), ("schema.org", d_sdo, d_foaf | d_dct)):
    back = {(canon(y), canon(x)) for x, y in others}
    for s, x in sorted(d):
        target_known = any(x.startswith(p) for p in ("http://schema.org/", "https://schema.org/", "http://purl.org/dc/terms/", "http://xmlns.com/foaf/0.1/"))
        if target_known:
            recip.append({"declared_by": name, "claim": f"{s} = {x}",
                          "reciprocated": (canon(s), canon(x)) in back,
                          "target_iri_exists_in_target_file": None})
sdo_iris = {str(s) for s in sdo.subjects()}
dct_iris = {str(s) for s in dct.subjects()}
foaf_iris = {str(s) for s in foaf.subjects()}
for r in recip:
    x = r["claim"].split(" = ")[1]
    r["target_iri_exists_in_target_file"] = x in (sdo_iris | dct_iris | foaf_iris)
    r["target_exists_after_http_to_https"] = canon(x) in (sdo_iris | dct_iris | foaf_iris)
res["declarations_between_the_three"] = recip
res["schemaorg_outward_equivalences"] = {
    "count": len(d_sdo),
    "targets_by_host": Counter(re.sub(r"^https?://([^/]+)/.*$", r"\1", x) for _, x in d_sdo).most_common(8),
    "mentions_foaf": sorted(p for p in d_sdo if "foaf" in p[1])[:5],
}
res["schemaorg_disjoint"] = [tuple(map(str, d)) for d in A.ontos["schema.org"].disj]

with open(OUT, "w") as fh:
    json.dump(res, fh, indent=1, ensure_ascii=False)
for k in ("names_propose_logic_filters", "random_wrong_by_criterion", "true_mappings_flagged"):
    print(k)
    print(json.dumps(res[k], indent=1, ensure_ascii=False))
print("homonyms:", res["homonyms_same_name_not_in_reference"]["count"])
for h in homonyms[:10]:
    print("   ", h)
print("synonyms:", len(synonyms), "of", tot["ref"])
for s in synonyms[:8]:
    print("   ", s)
print("declarations between FOAF / schema.org / DCMI:")
for r in recip:
    print("   ", r)
print("schema.org outward:", res["schemaorg_outward_equivalences"])
print("schema.org disjoint:", res["schemaorg_disjoint"])
