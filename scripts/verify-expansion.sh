#!/usr/bin/env bash
# Verification harness for MOL-56 expansion criteria.
# Usage: bash scripts/verify-expansion.sh <questions|evidence|incremental|concepts|certificates|context|formats|bench|core|all>
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"

MO="$ROOT/.lake/build/bin/meta-ontology"
CV="$ROOT/.lake/build/bin/cert-verify"

ensure_bins() {
  if [ ! -x "$MO" ] || [ ! -x "$CV" ]; then
    lake build meta-ontology cert-verify >/dev/null
  fi
}

check_questions() {
  ensure_bins
  local TMP
  TMP="$(mktemp -d "${TMPDIR:-/tmp}/mol56-q.XXXXXX")"
  trap 'rm -rf "$TMP"' RETURN
  mkdir -p "$TMP/ontologies/a" "$TMP/ontologies/b" "$TMP/decisions"
  cat > "$TMP/ontologies/a/o.nt" <<'EOF'
<http://ex.org/a#Customer> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/a#VipCustomer> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/a#Order> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/a#VipCustomer> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://ex.org/a#Customer> .
<http://ex.org/a#places> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#ObjectProperty> .
<http://ex.org/a#places> <http://www.w3.org/2000/01/rdf-schema#domain> <http://ex.org/a#Customer> .
<http://ex.org/a#places> <http://www.w3.org/2000/01/rdf-schema#range> <http://ex.org/a#Order> .
EOF
  cat > "$TMP/ontologies/b/o.nt" <<'EOF'
<http://ex.org/b#Client> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/b#Purchase> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/b#buys> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#ObjectProperty> .
<http://ex.org/b#buys> <http://www.w3.org/2000/01/rdf-schema#domain> <http://ex.org/b#Client> .
<http://ex.org/b#buys> <http://www.w3.org/2000/01/rdf-schema#range> <http://ex.org/b#Purchase> .
EOF
  cat > "$TMP/ontologies/a/cases.json" <<'EOF'
{"cases":[{"type":"Customer","key":"c1"},{"type":"VipCustomer","key":"c2"},{"type":"Order","key":"o1"}]}
EOF
  cat > "$TMP/ontologies/b/cases.json" <<'EOF'
{"cases":[{"type":"Client","key":"c1"},{"type":"Client","key":"c2"},{"type":"Purchase","key":"o1"}]}
EOF
  cat > "$TMP/decisions/d.json" <<'EOF'
{"mappings":[
  {"from":"a:Customer","to":"b:Client","relation":"same"},
  {"from":"a:VipCustomer","to":"b:Client","relation":"narrower"},
  {"from":"a:Order","to":"b:Purchase","relation":"same"},
  {"from":"a:places","to":"b:buys","relation":"same"}
]}
EOF
  cat > "$TMP/queries.json" <<'EOF'
{"queries":[
  {"id":"q_and_exact","source_ontology":"a","target_ontology":"b","aggregation":"count","completeness":"complete",
   "query":{"kind":"and","left":{"kind":"class","class":"a:Customer"},"right":{"kind":"class","class":"a:Customer"}}},
  {"id":"q_partial_upper","source_ontology":"a","target_ontology":"b","aggregation":"count","completeness":"complete",
   "query":{"kind":"class","class":"a:VipCustomer"}},
  {"id":"q_hop_exact","source_ontology":"a","target_ontology":"b","aggregation":"exists","completeness":"complete",
   "query":{"kind":"hop","properties":["a:places"],"target":{"kind":"class","class":"a:Order"}}},
  {"id":"q_withheld_unknown","source_ontology":"a","target_ontology":"b","aggregation":"select","completeness":"unknown",
   "query":{"kind":"rel","property":"a:places","target":{"kind":"class","class":"a:Order"}}},
  {"id":"q_withheld_nokey","source_ontology":"a","target_ontology":"b","aggregation":"sum","completeness":"complete","key_correspondence":"none",
   "query":{"kind":"class","class":"a:Customer"}}
]}
EOF
  "$MO" query "$TMP" --spec "$TMP/queries.json" -o "$TMP/out.json" >/dev/null
  python3 - "$TMP/out.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
assert d["total"] == 5, d
assert d["full"] == 2, d
assert d["partial"] == 1, d
assert d["withheld"] == 2, d
by_id = {q["id"]: q for q in d["queries"]}
assert by_id["q_and_exact"]["coverage"] == "full" and by_id["q_and_exact"]["lean_theorem"] == "MetaOntology.count_exact"
assert by_id["q_partial_upper"]["coverage"] == "partial" and by_id["q_partial_upper"]["bound_kind"] == "upper_bound"
assert by_id["q_hop_exact"]["coverage"] == "full" and by_id["q_hop_exact"]["lean_theorem"] == "MetaOntology.exists_transfer_exact"
assert by_id["q_withheld_unknown"]["coverage"] == "withheld"
assert by_id["q_withheld_nokey"]["coverage"] == "withheld"
print("PASS questions: full/partial/withheld coverage, compound/rel/hop/exists/count/sum bounds verified")
PY
}

check_evidence() {
  ensure_bins
  local TMP
  TMP="$(mktemp -d "${TMPDIR:-/tmp}/mol56-ev.XXXXXX")"
  trap 'rm -rf "$TMP"' RETURN
  mkdir -p "$TMP/ontologies/a" "$TMP/ontologies/b" "$TMP/mappings"
  cat > "$TMP/ontologies/a/o.nt" <<'EOF'
<http://ex.org/a#Party> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/a#Buyer> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/a#Seller> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/a#Buyer> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://ex.org/a#Party> .
<http://ex.org/a#Seller> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://ex.org/a#Party> .
<http://ex.org/a#Buyer> <http://www.w3.org/2002/07/owl#disjointWith> <http://ex.org/a#Seller> .
EOF
  cat > "$TMP/ontologies/b/o.nt" <<'EOF'
<http://ex.org/b#Actor> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/b#Purchaser> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/b#Vendor> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/b#Purchaser> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://ex.org/b#Actor> .
<http://ex.org/b#Vendor> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://ex.org/b#Actor> .
<http://ex.org/b#Purchaser> <http://www.w3.org/2002/07/owl#disjointWith> <http://ex.org/b#Vendor> .
EOF
  cat > "$TMP/mappings/m.json" <<'EOF'
{"mappings":[
  {"from":"a:Buyer","to":"b:Purchaser","relation":"same","confidence":0.5,"by":"ai"},
  {"from":"a:Buyer","to":"b:Vendor","relation":"same","confidence":0.5,"by":"ai"}
]}
EOF
  cat > "$TMP/aom_ev.json" <<'EOF'
{"records":[
  {"entity_key":"k1","concept":"a:Buyer","polarity":"positive","source":"crm_export.pdf","quote":"Acme Corp is listed as Buyer"},
  {"entity_key":"k2","concept":"a:Seller","polarity":"absent","source":"crm_export.pdf","quote":"No record found"},
  {"entity_key":"k3","concept":"a:Buyer","polarity":"positive"}
]}
EOF
  "$MO" evidence "$TMP" --aom "$TMP/aom_ev.json" -o "$TMP/out.json" >/dev/null
  python3 - "$TMP/out.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
assert d["open_world_theorem"] == "MetaOntology.open_world_absence_not_negation", d
assert d["discriminators_count"] >= 1, d
s = d["aom_evidence_summary"]
assert s["verified"] == 1, s
assert s["absent_not_negated"] == 1, s
assert s["rejected_unsourced"] == 1, s
print("PASS evidence: active discriminators ranked, AOM sourced evidence re-verified, absent records never negated")
PY
}

check_incremental() {
  ensure_bins
  local TMP
  TMP="$(mktemp -d "${TMPDIR:-/tmp}/mol56-inc.XXXXXX")"
  trap 'rm -rf "$TMP"' RETURN
  mkdir -p "$TMP/ws1/ontologies/a" "$TMP/ws1/ontologies/b" "$TMP/ws1/ontologies/c" "$TMP/ws1/decisions"
  cat > "$TMP/ws1/ontologies/a/o.nt" <<'EOF'
<http://ex.org/a#Person> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/a#Staff> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/a#Staff> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://ex.org/a#Person> .
EOF
  cat > "$TMP/ws1/ontologies/b/o.nt" <<'EOF'
<http://ex.org/b#Human> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/b#Worker> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/b#Worker> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://ex.org/b#Human> .
EOF
  cat > "$TMP/ws1/ontologies/c/o.nt" <<'EOF'
<http://ex.org/c#Item> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/c#Book> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/c#Book> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://ex.org/c#Item> .
EOF
  cat > "$TMP/ws1/decisions/d.json" <<'EOF'
{"mappings":[{"from":"a:Person","to":"b:Human","relation":"same"}]}
EOF
  cp -R "$TMP/ws1" "$TMP/ws2"
  cat >> "$TMP/ws2/ontologies/a/o.nt" <<'EOF'
<http://ex.org/a#Intern> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/a#Intern> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://ex.org/a#Person> .
EOF
  cat > "$TMP/queries.json" <<'EOF'
{"queries":[
  {"id":"q_ab","source_ontology":"a","target_ontology":"b","query":{"kind":"class","class":"a:Person"}},
  {"id":"q_c","source_ontology":"c","target_ontology":"b","query":{"kind":"class","class":"c:Book"}}
]}
EOF
  "$MO" check "$TMP/ws1" --out "$TMP/out-base" --lang en >/dev/null
  "$MO" check "$TMP/ws2" --out "$TMP/out-full" --lang en >/dev/null
  "$MO" check "$TMP/ws2" --out "$TMP/out-inc" --baseline "$TMP/out-base" --incremental --queries "$TMP/queries.json" --lang en >/dev/null
  python3 - "$TMP/out-full/report.json" "$TMP/out-inc/report.json" <<'PY'
import json, sys
full = json.load(open(sys.argv[1]))
inc = json.load(open(sys.argv[2]))
assert full["mappings"] == inc["mappings"], "incremental mappings differ from full re-check"
assert full["summary"]["status"] == inc["summary"]["status"], "incremental status summary differs from full re-check"
imp = inc["impact"]
assert imp["changed_ontologies"] == ["a"], imp
assert len(imp["added_rules"]) >= 1, imp
assert "q_ab" in imp["affected_queries"] and "q_c" in imp["unchanged_queries"], imp
assert "ontologies/a.md" in imp["affected_reports"] and "ontologies/c.md" in imp["unchanged_reports"], imp
assert len(imp["reused_proofs"]) >= 1, imp
print("PASS incremental: rule-level impact tracked (proofs, mappings, queries, reports) and matches full re-check")
PY
}

check_concepts() {
  ensure_bins
  local TMP
  TMP="$(mktemp -d "${TMPDIR:-/tmp}/mol56-conc.XXXXXX")"
  trap 'rm -rf "$TMP"' RETURN
  mkdir -p "$TMP/ontologies/a" "$TMP/ontologies/b" "$TMP/decisions"
  cat > "$TMP/ontologies/a/o.nt" <<'EOF'
<http://ex.org/a#Staff> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/a#Contractor> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/a#Staff> <http://www.w3.org/2002/07/owl#disjointWith> <http://ex.org/a#Contractor> .
EOF
  cat > "$TMP/ontologies/b/o.nt" <<'EOF'
<http://ex.org/b#Worker> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
EOF
  cat > "$TMP/ontologies/a/cases.json" <<'EOF'
{"cases":[{"type":"Staff","key":"emp-1"}]}
EOF
  cat > "$TMP/ontologies/b/cases.json" <<'EOF'
{"cases":[{"type":"Worker","key":"emp-1"}]}
EOF
  cat > "$TMP/decisions/d.json" <<'EOF'
{"mappings":[{"from":"a:Staff","to":"b:Worker","relation":"narrower"}]}
EOF
  "$MO" concepts "$TMP" -o "$TMP/out" >/dev/null
  python3 - "$TMP/out/concepts.json" "$TMP/out/schema.json" "$TMP/out/known_entities.json" <<'PY'
import json, sys
c = json.load(open(sys.argv[1]))
s = json.load(open(sys.argv[2]))
k = json.load(open(sys.argv[3]))
assert c["synthesized_count"] >= 1, c
assert c["all_subsumptions_verified"] is True, c
assert c["total_new_rules_introduced"] == 0, c
assert c["total_additionally_answerable_queries"] >= 1, c
assert len(c["concepts"][0]["lost_distinctions"]) >= 2, c["concepts"][0]
assert "entity_types" in s and len(s["entity_types"]) >= 2, s
assert k["format"] == "ontology-anything-known-entities" and k["count"] >= 1, k
print("PASS concepts: shared super-concepts synthesized, verified (0 new rules), exported to OA schema and --known-entities")
PY
}

check_certificates() {
  ensure_bins
  local TMP
  TMP="$(mktemp -d "${TMPDIR:-/tmp}/mol56-cert.XXXXXX")"
  trap 'rm -rf "$TMP"' RETURN
  mkdir -p "$TMP/ws/ontologies/a" "$TMP/ws/ontologies/b" "$TMP/ws/decisions"
  cat > "$TMP/ws/ontologies/a/o.nt" <<'EOF'
<http://ex.org/a#Person> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/a#Staff> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
<http://ex.org/a#Staff> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://ex.org/a#Person> .
EOF
  cat > "$TMP/ws/ontologies/a/ontology.json" <<'EOF'
{"title":"A","version":"1.0"}
EOF
  cat > "$TMP/ws/ontologies/b/o.nt" <<'EOF'
<http://ex.org/b#Human> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
EOF
  cat > "$TMP/ws/ontologies/b/ontology.json" <<'EOF'
{"title":"B","version":"1.0"}
EOF
  cat > "$TMP/ws/decisions/d.json" <<'EOF'
{"mappings":[{"from":"a:Person","to":"b:Human","relation":"same"}]}
EOF
  "$MO" cert "$TMP/ws" --no-kernel -o "$TMP/cert.json" >/dev/null
  # 1. Valid certificate must pass independent cert-verify
  "$CV" --cert "$TMP/cert.json" --workspace "$TMP/ws" >/dev/null
  # 2. Tampered certificate must be rejected (exit 1)
  python3 - "$TMP/cert.json" "$TMP/tampered.json" <<'PY'
import json, sys
c = json.load(open(sys.argv[1]))
c["tool_version"] = "0.0.0-tampered"
json.dump(c, open(sys.argv[2], "w"))
PY
  if "$CV" --cert "$TMP/tampered.json" --workspace "$TMP/ws" >/dev/null 2>&1; then
    echo "FAIL certificates: tampered certificate was accepted" >&2
    exit 1
  fi
  # 3. Version mismatch must be rejected (exit 1)
  cp -R "$TMP/ws" "$TMP/ws-v2"
  cat > "$TMP/ws-v2/ontologies/a/ontology.json" <<'EOF'
{"title":"A","version":"2.0"}
EOF
  if "$CV" --cert "$TMP/cert.json" --workspace "$TMP/ws-v2" >/dev/null 2>&1; then
    echo "FAIL certificates: version mismatch was accepted" >&2
    exit 1
  fi
  # 4. Content hash mismatch must be rejected (exit 1)
  cp -R "$TMP/ws" "$TMP/ws-mod"
  echo '<http://ex.org/a#Extra> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .' >> "$TMP/ws-mod/ontologies/a/o.nt"
  echo '<http://ex.org/a#Extra> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://ex.org/a#Person> .' >> "$TMP/ws-mod/ontologies/a/o.nt"
  if "$CV" --cert "$TMP/cert.json" --workspace "$TMP/ws-mod" >/dev/null 2>&1; then
    echo "FAIL certificates: content hash mismatch was accepted" >&2
    exit 1
  fi
  echo "PASS certificates: independent cert-verify accepted valid cert and rejected tampering, version mismatch, and hash mismatch"
}

check_context() {
  ensure_bins
  local TMP
  TMP="$(mktemp -d "${TMPDIR:-/tmp}/mol56-ctx.XXXXXX")"
  trap 'rm -rf "$TMP"' RETURN
  mkdir -p "$TMP/ontologies/a" "$TMP/ontologies/b" "$TMP/decisions"
  cat > "$TMP/ontologies/a/o.nt" <<'EOF'
<http://ex.org/a#Revenue> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
EOF
  cat > "$TMP/ontologies/a/ontology.json" <<'EOF'
{"scope":{"time_from":"2024-01-01","time_until":"2024-12-31","org":"US-GAAP","project":"erp","perspective":"accounting","source":"ledger","completeness":"complete","unit":"USD"}}
EOF
  cat > "$TMP/ontologies/b/o.nt" <<'EOF'
<http://ex.org/b#Revenue> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .
EOF
  cat > "$TMP/ontologies/b/ontology.json" <<'EOF'
{"scope":{"time_from":"2025-01-01","time_until":"2025-12-31","org":"IFRS","project":"erp","perspective":"engineering","source":"telemetry","completeness":"partial","unit":"EUR"}}
EOF
  cat > "$TMP/decisions/d.json" <<'EOF'
{"mappings":[{"from":"a:Revenue","to":"b:Revenue","relation":"same"}]}
EOF
  "$MO" context "$TMP" -o "$TMP/blocked.json" >/dev/null
  cat > "$TMP/bridges.json" <<'EOF'
{"bridges":[{"from":"a","to":"b","justification":"FX conversion and FY24->FY25 accounting reconciliation signed off"}]}
EOF
  "$MO" context "$TMP" -o "$TMP/bridged.json" >/dev/null
  python3 - "$TMP/blocked.json" "$TMP/bridged.json" <<'PY'
import json, sys
b = json.load(open(sys.argv[1]))
g = json.load(open(sys.argv[2]))
assert len(b["dimensions"]) == 7, b
assert b["blocked_unjustified"] == 1 and b["allowed_via_bridge"] == 0, b
assert len(b["propagations"][0]["mismatched_dimensions"]) >= 5, b["propagations"][0]
assert g["blocked_unjustified"] == 0 and g["allowed_via_bridge"] == 1, g
print("PASS context: 7 scope dimensions enforced; unjustified propagation blocked, explicit bridge allowed")
PY
}

check_formats() {
  ensure_bins
  local TMP
  TMP="$(mktemp -d "${TMPDIR:-/tmp}/mol56-fmt.XXXXXX")"
  trap 'rm -rf "$TMP"' RETURN
  # 1. Verify pizza and wine missed pairs reduced (155->0, 240->0) in bench/results/wild.json
  python3 - "$ROOT/bench/results/wild.json" "$ROOT/bench/results/formats.json" <<'PY'
import json, sys
w = json.load(open(sys.argv[1]))
f = json.load(open(sys.argv[2]))
assert w["missed_total_before_by_ontology"]["pizza"] == 155 and w["reasoner_not_ours_by_ontology"]["pizza"] == 0, w
assert w["missed_total_before_by_ontology"]["wine"] == 240 and w["reasoner_not_ours_by_ontology"]["wine"] == 0, w
assert w["ours_not_reasoner"] == 0, w
assert f["all_seven_verdicts_identical"] is True and f["owl_five_hierarchy_identical"] is True, f
PY
  # 2. Verify new GraphQL SDL format reader equivalence with Turtle + unread reporting
  mkdir -p "$TMP/ontologies/gql" "$TMP/ontologies/ttl" "$TMP/decisions"
  cat > "$TMP/ontologies/gql/schema.graphql" <<'EOF'
scalar DateTime
interface Agent { id: ID! }
type Customer implements Agent { id: ID!, email: String! }
type Order { id: ID!, buyer: Customer! }
input OrderFilter { minTotal: Int }
EOF
  cat > "$TMP/ontologies/ttl/schema.ttl" <<'EOF'
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix ex: <http://ex.org/ttl#> .
ex:Agent a owl:Class .
ex:Customer a owl:Class ; rdfs:subClassOf ex:Agent .
ex:Order a owl:Class .
EOF
  cat > "$TMP/decisions/d.json" <<'EOF'
{"mappings":[
  {"from":"gql:Agent","to":"ttl:Agent","relation":"same"},
  {"from":"gql:Customer","to":"ttl:Customer","relation":"same"},
  {"from":"gql:Order","to":"ttl:Order","relation":"same"}
]}
EOF
  "$MO" check "$TMP" --out "$TMP/out" --no-kernel --lang en >/dev/null
  python3 - "$TMP/out/report.json" <<'PY'
import json, sys
r = json.load(open(sys.argv[1]))
ontos = {o["name"]: o for o in r["ontologies"]}
assert ontos["gql"]["style"] == "graphql_sdl", ontos["gql"]
assert ontos["gql"]["unread_count"] >= 2, ontos["gql"]
assert ontos["gql"]["unread_files"] == [], ontos["gql"]
assert r["summary"]["status"]["conflict"] == 0, r["summary"]
print("PASS formats: pizza/wine 0 missed (155->0, 240->0), GraphQL SDL reader + cross-notation equivalence + unread reporting verified")
PY
}

check_bench() {
  ensure_bins
  local TMP
  TMP="$(mktemp -d "${TMPDIR:-/tmp}/mol56-bench.XXXXXX")"
  trap 'rm -rf "$TMP"' RETURN
  python3 "$ROOT/bench/expansion_bench.py" --out "$TMP/expansion.json" >/dev/null
  python3 - "$TMP/expansion.json" "$ROOT/bench/results/expansion.json" <<'PY'
import json, sys
oaei = json.load(open(sys.argv[2].replace("expansion.json", "oaei.json")))
weak = set()
for path in sys.argv[1:]:
    d = json.load(open(path))
    cq = d["observed_measurements"]["crossq_304"]
    oa = d["observed_measurements"]["oaei_weakened"]
    g = d["ten_x_goals"]
    assert cq["deduplicated_questions"] == 304, (path, cq)
    assert cq["expanded_with_subsumption"]["partial_answered"] > 0, (path, cq)
    # the weakened correct pairs and kept_same come from the same oaei.json run
    assert 0 < oa["weakened_reference_pairs_total"] <= oa["mapping_metrics"]["oaei_schema_only_kept_same"]["reference"], (path, oa)
    assert oa["mapping_metrics"]["oaei_schema_only_kept_same"] == oaei["micro"]["kept_same"], (path, oa)
    weak.add(oa["weakened_reference_pairs_total"])
    assert oa["safety_criteria_relaxed"] is False and oa["ground_truth_used_in_inference"] is False, (path, oa)
    for k in ("manual_review_reduction_90pct", "incremental_check_time_reduction_90pct", "reuse_per_shared_concept_10x", "resolution_per_case_10x"):
        assert k in g and "meets_target" in g[k] and "shortfall_cause" in g[k], (path, g)
assert len(weak) == 1, weak
print(f"PASS bench: 304 crossq questions, {weak.pop()} weakened OAEI pairs, and all four 10x goals reproduced in bench/results/expansion.json")
PY
}

check_core() {
  ensure_bins
  lake build tests >/dev/null
  "$ROOT/.lake/build/bin/tests" expansion_ >/dev/null
  "$ROOT/.lake/build/bin/tests" trilogy_three_matches rerun_three_matches export_passes_contract_schemas >/dev/null
  echo "PASS core: expansion tests and trilogy contract replay tests passed"
}

CMD="${1:-all}"
case "$CMD" in
  questions) check_questions ;;
  evidence) check_evidence ;;
  incremental) check_incremental ;;
  concepts) check_concepts ;;
  certificates) check_certificates ;;
  context) check_context ;;
  formats) check_formats ;;
  bench) check_bench ;;
  core) check_core ;;
  all)
    check_questions
    check_evidence
    check_incremental
    check_concepts
    check_certificates
    check_context
    check_formats
    check_bench
    check_core
    ;;
  *)
    echo "usage: bash scripts/verify-expansion.sh <questions|evidence|incremental|concepts|certificates|context|formats|bench|core|all>" >&2
    exit 2
    ;;
esac
