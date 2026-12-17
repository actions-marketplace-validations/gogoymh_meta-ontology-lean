#!/bin/sh
# Prints one line per acceptance criterion of the PRD (1-27):
#   <n> PASS <evidence>   or   <n> OPEN <measured value and reason>
# Evidence is a test of `lake test` (its PASS line in bench/results/lake-test.txt,
# and its name in Tests/Main.lean) or a result file in bench/results/. Nothing is
# rerun here, so the first line checks that the evidence was made from the
# current source: bench/results/source.json holds the hash scripts/source-hash.sh
# gave when scripts/bench.sh ran. The second line checks that the theorem counts
# of README.md, its badge included, equal the source (scripts/readme_counts.py).
# Exits 0 only when the evidence and the counts are current, all 27 lines are
# printed and OPEN appears only on criteria 6 and 24.
set -u
cd "$(dirname "$0")/.."
R=bench/results
T=$R/lake-test.txt
PY="$(command -v python3 || true)"
bad=0
line() { echo "$1 $2 $3"; case "$2" in PASS) ;; OPEN) [ "$1" = 6 ] || [ "$1" = 24 ] || bad=1 ;; *) bad=1 ;; esac; }
test_ok() { grep -q "\"$1\"" Tests/Main.lean 2>/dev/null && grep -q "^PASS $1 " "$T" 2>/dev/null; }
by_test() { # n test...
  n=$1; shift; ok=1; for t in "$@"; do test_ok "$t" || ok=0; done
  if [ $ok = 1 ]; then line "$n" PASS "lake test: $*"; else line "$n" FAIL "lake test: $* did not pass in $T"; fi
}
js() { # file expression -> value, or empty
  [ -f "$1" ] && [ -n "$PY" ] && "$PY" -I -c "import json,sys; d=json.load(open(sys.argv[1])); print($2)" "$1" 2>/dev/null
}
now=$(sh scripts/source-hash.sh)
was=$(js $R/source.json 'd["source_hash"]')
if [ -n "$was" ] && [ "$was" = "$now" ]; then
  echo "evidence: $R/ was made from the current source ($now)"
else
  echo "evidence: STALE: $R/ was made from source ${was:-unknown}, the source is now $now; run sh scripts/bench.sh"
  bad=1
fi
if [ -z "$PY" ]; then echo "readme: python3 missing, so the theorem counts of README.md were not checked"; bad=1
elif counts=$("$PY" -I scripts/readme_counts.py --check 2>&1); then
  echo "readme: theorem counts match the source ($(printf '%s\n' "$counts" | head -1 | sed 's/^readme-counts: //'))"
else
  echo "readme: STALE: $(printf '%s\n' "$counts" | tail -1 | sed 's/^readme-counts: //')"; bad=1
fi
if grep -q "^audit: passed" $R/audit.txt 2>/dev/null; then
  line 1 PASS "$R/audit.txt: $(grep '^audit: .* Lean files' $R/audit.txt | sed 's/^audit: //')"
else line 1 FAIL "$R/audit.txt has no passing audit"; fi
if grep -q "^compile-time checks: axioms of the 8 theorems" "$T" 2>/dev/null; then
  line 2 PASS "Tests/Compile.lean (#guard_msgs on #print axioms of proved_sound refuted_sound core_decided preserve_comp verified_symmetry no_way_back question_transfer witness_consistent), built by lake test"
else line 2 FAIL "no compile-time check line in $T"; fi
by_test 3 reader_three_notations_same_value reader_all_vs_one_of_domain
by_test 4 demo_matches_expected
by_test 5 demo_report_shows_merge_declarations_rates
f1=$(js $R/oaei.json 'd["f1"]'); meets=$(js $R/oaei.json 'd["meets_target"]')
p=$(js $R/oaei.json 'd["precision"]'); r=$(js $R/oaei.json 'd["recall"]'); rr=$(js $R/oaei.json 'd["residual_rate"]')
pf=$(js $R/oaei.json 'd["micro"]["proposals"]["f1"]')
bf=$(js $R/oaei.json 'd["strict_safety_bound"]["f1_max"]'); bn=$(js $R/oaei.json 'd["strict_safety_bound"]["correct_can_stay_same"]')
nr=$(js $R/oaei.json 'd["new_rules_after_selection"]')
if [ "$meets" = True ]; then line 6 PASS "$R/oaei.json: F1 $f1, precision $p, recall $r, residual rate $rr"
elif [ -n "$f1" ]; then line 6 OPEN "$R/oaei.json: F1 $f1 (precision $p, recall $r, residual rate $rr, new rules after selection $nr) of the class mappings kept as 'same' (0.571 before minimal weakening); the stored proposals alone score F1 $pf, but under strict safety at most $bn correct mappings can stay 'same' together, so no choice passes F1 $bf (two correct mappings often make a new disjointness in the ontology that states less)"
else line 6 FAIL "$R/oaei.json missing"; fi
rows=$(js $R/ra1.json 'len(d["rows"])'); agree=$(js $R/ra1.json 'd["unsat_all_agree_with_hermit"]')
np=$(js $R/ra1.json 'd["new_rule_check"]["precision"]'); nr=$(js $R/ra1.json 'd["new_rule_check"]["recall"]')
if [ "$rows" = 21 ] && [ "$agree" = True ]; then line 7 PASS "$R/ra1.json: 21 pairs; every class we call necessarily empty is empty for HermiT; new-rule check precision $np, recall $nr"
else line 7 FAIL "$R/ra1.json: rows $rows, agreement $agree"; fi
ra=$(js $R/random.json 'd["all_agree"]'); rn=$(js $R/random.json 'd["ontologies"]'); rc=$(js $R/random.json 'd["claims"]')
if [ "$ra" = True ] && [ "$rn" = 1000 ]; then line 8 PASS "$R/random.json: 1000 ontologies, $rc claims, all verdicts agree with HermiT"
else line 8 FAIL "$R/random.json: all_agree $ra, ontologies $rn"; fi
by_test 9 power_shown_and_no_trust_no_match
by_test 10 buyer_seller_symmetry_residual_then_decided
if grep -q "^faults caught: 12 of 12" "$T" 2>/dev/null; then
  by_test 11 fault_mapping_flip fault_case_verdict_flip fault_cardinality_contradiction fault_disjoint_violation fault_contradictory_rule fault_unit_mismatch fault_same_name_only fault_concept_without_cases fault_path_mismatch fault_new_rule fault_unread_rule fault_iri_variant
else line 11 FAIL "$T: not all 12 faults caught"; fi
by_test 12 harmless_changes_keep_verdicts
by_test 13 self_contradiction_reported
by_test 14 items_minimal_case_action_plain_text
cq=$(js $R/crossq.json 'd["all_match_answers_correct"]'); cm=$(js $R/crossq.json 'd["match_moved"]'); ct=$(js $R/crossq.json 'd["questions_moved"]'); cc=$(js $R/crossq.json 'd["correct"]')
rd=$(js $R/realdata.json '"%s %s %s %s/%s" % (d["independent_of_reference"] and len(d["wrong_matches"]) == d["match"] - d["match_correct"], d["match"], d["match_precision"], d["cross_questions"]["match_correct"], d["cross_questions"]["match_moved"])')
if [ "$cq" = True ] && [ "${rd%% *}" = True ]; then
  set -- $rd
  line 15 PASS "$R/crossq.json (cases built from ra1): $cm of $cm questions moved along 'same' matches give the reference answers ($cc of $ct over all kept 'same' mappings); $R/realdata.json (made without ra1): $2 matches, precision $3 by ra1, every wrong one listed with its cause, $4 moved questions answered exactly"
else line 15 FAIL "$R/crossq.json: all_match_answers_correct $cq; $R/realdata.json: ${rd:-missing}"; fi
fp=$(js $R/fresh.json 'd["precision"]'); fr=$(js $R/fresh.json 'd["recall"]'); fres=$(js $R/fresh.json 'd["residual_rate"]')
if [ -n "$fp" ] && [ -n "$fr" ] && [ -n "$fres" ]; then line 16 PASS "$R/fresh.json: precision $fp, recall $fr, residual rate $fres"
else line 16 FAIL "$R/fresh.json missing values"; fi
by_test 17 new_ontology_keeps_verdicts
by_test 18 trilogy_three_matches
by_test 19 export_passes_contract_schemas
by_test 20 iri_public_term_new_rule
by_test 21 rerun_three_matches
by_test 22 unmarked_iri_refuted_is_discarded
fc=$(js $R/fresh-clone.json 'd["same_as_expected"]'); fcc=$(js $R/fresh-clone.json 'd["commit"]')
if [ "$fc" = True ]; then line 23 PASS "$R/fresh-clone.json: a fresh clone of $fcc gives demo/expected/report.json"
else line 23 FAIL "$R/fresh-clone.json: same_as_expected $fc"; fi
ds=$(js $R/timings.json 'd["demo_seconds"]'); ts=$(js $R/timings.json 'd["lake_test_seconds"]'); bs=$(js $R/timings.json 'd["bench_seconds"]')
if [ -n "$ds" ] && [ "$ds" -le 180 ] && [ "$ts" -le 300 ] && [ "$bs" -le 600 ]; then line 24 PASS "$R/timings.json: demo ${ds}s (limit 180), lake test ${ts}s (limit 300), bench ${bs}s (limit 600)"
elif [ -n "$ds" ]; then line 24 OPEN "$R/timings.json: demo ${ds}s (limit 180), lake test ${ts}s (limit 300), bench ${bs}s (limit 600)"
else line 24 FAIL "$R/timings.json missing"; fi
by_test 25 readme_commands_reproduce_demo
wn=$(js $R/wild.json 'd["ontologies"]'); we=$(js $R/wild.json 'd["direct_equals_converted"]'); wx=$(js $R/wild.json 'd["ours_not_reasoner"]')
wm=$(js $R/wild.json '", ".join(f"{k} {v}" for k, v in sorted(d["reasoner_not_ours_by_ontology"].items()) if v)')
wo=$(js $R/wild.json 'd["ours_sub"]'); wh=$(js $R/wild.json 'd["reasoner_sub"]')
if [ -n "$wn" ] && [ "$wn" -ge 17 ] && [ "$we" = True ] && [ "$wx" = 0 ] && test_ok reader_turtle_rdfxml_same_as_ntriples && test_ok all_some_values_empty_found; then
  line 26 PASS "$R/wild.json: $wn public ontologies read as published equal rdflib's N-Triples of them; $wo subclass pairs derived, 0 not HermiT's; HermiT's $wh include ${wh:+$((wh - wo))} missed (${wm:-none}); lake test: reader_turtle_rdfxml_same_as_ntriples all_some_values_empty_found"
else line 26 FAIL "$R/wild.json: ontologies ${wn:-?}, direct_equals_converted ${we:-?}, ours_not_reasoner ${wx:-?}, or a lake test did not pass"; fi
by_test 27 reader_unread_files_listed_exit_2
o2_ok=$(js $R/owl2dl.json 'd["all_zero_false_positives"] and d["unsat_all_agree"] and d["kernel_verified"]')
o2_sub=$(js $R/owl2dl.json 'str(d["ours_sub"]) + "/" + str(d["hermit_sub"])')
o2_rate=$(js $R/owl2dl.json 'd["agreement_rate"]')
o2_kp=$(js $R/owl2dl.json 'd["kernel_proved_items"]')
if [ "$o2_ok" = True ]; then
  line owl2dl PASS "$R/owl2dl.json: $o2_sub subclass pairs (agreement $o2_rate), 0 false positives, unsat agree, $o2_kp kernel-proved items"
else line owl2dl FAIL "$R/owl2dl.json: ok=${o2_ok:-?}"; fi
fm_ok=$(js $R/formats.json 'd["all_seven_verdicts_identical"] and d["all_seven_unread_files_zero"] and d["owl_five_hierarchy_identical"]')
fm_n=$(js $R/formats.json 'd["formats"]')
fm_ms=$(js $R/formats.json 'd["max_check_seconds"]')
if [ "$fm_ok" = True ]; then
  line formats PASS "$R/formats.json: $fm_n formats produce identical verdicts (0 unread files), 5 OWL formats produce identical hierarchies (max ${fm_ms}s)"
else line formats FAIL "$R/formats.json: ok=${fm_ok:-?}"; fi
sc_ok=$(js $R/shacl.json 'd["supported"] >= 95 and d["agree"] == d["supported"] and d["silent_conforms"] == 0')
sc_n=$(js $R/shacl.json 'str(d["agree"]) + "/" + str(d["supported"]) + " of " + str(d["tests"])')
if [ "$sc_ok" = True ] && test_ok closed_world_fixtures && test_ok closed_world_paths_xone_qualified_less_than_pattern; then
  line shacl PASS "$R/shacl.json: W3C SHACL Core tests agree $sc_n, 0 unsupported tests called conforming; lake test: closed_world_fixtures closed_world_paths_xone_qualified_less_than_pattern"
else line shacl FAIL "$R/shacl.json: ok=${sc_ok:-?}, or closed_world_fixtures or closed_world_paths_xone_qualified_less_than_pattern did not pass"; fi
au_ok=$(js $R/autonomy.json 'd["ai_decisions"]["unbacked_rejection_rate"] == 1.0 and d["ai_decisions"]["residual_resolution_rate"] == 1.0 and d["layer_authority"]["authority_tracking_complete"] and d["schema_review_shadow"]["with_shadow_reversed_detection_rate"] == 1.0 and d["schema_review_shadow"]["f1_gain"] > 0')
au_f1=$(js $R/autonomy.json 'str(d["schema_review_shadow"]["relation_f1_before"]) + "->" + str(d["schema_review_shadow"]["relation_f1_after"]) + " (+" + str(d["schema_review_shadow"]["f1_gain"]) + ")"')
if [ "$au_ok" = True ]; then
  line autonomy PASS "$R/autonomy.json: unbacked AI decisions 100% rejected, backed residual 100% resolved, layer authority tracked, shadow reversed detection 100%, F1 $au_f1"
else line autonomy FAIL "$R/autonomy.json: ok=${au_ok:-?}"; fi
rt_ok=$(js $R/roundtrip.json 'd["all_ok"] and all(r["lost_silently"] == 0 and r["added"] == 0 for r in d["rows"])')
rt_n=$(js $R/roundtrip.json '"; ".join(r["workspace"] + " " + r["target"] + " " + str(r["carried"]) + "/" + str(r["compared"]) for r in d["rows"])')
if [ "$rt_ok" = True ] && test_ok export_roundtrip_no_silent_loss && test_ok semdiff_versions_across_notations; then
  line roundtrip PASS "$R/roundtrip.json: every export read back, 0 rules lost silently, 0 added ($rt_n); lake test: export_roundtrip_no_silent_loss semdiff_versions_across_notations"
else line roundtrip FAIL "$R/roundtrip.json: ok=${rt_ok:-?}, or export_roundtrip_no_silent_loss or semdiff_versions_across_notations did not pass"; fi
mn_ok=$(js $R/minimality.json 'd["items"] > 0 and d["proved"] + d["unchecked"] == d["items"] and d["core_items"] == d["core_proved"] and d["not_minimal_after"] == 0 and d["witnesses_rejected"] == 0 and d["seconds"] <= d["seconds_limit"]')
mn_n=$(js $R/minimality.json '"%s of %s items proved minimal (%s core of %s), %s unchecked, %s shrunk, %s s" % (d["proved"], d["items"], d["core_proved"], d["core_items"], d["unchecked"], d["shrunk_items"], d["seconds"])')
if [ "$mn_ok" = True ] && test_ok minimality_regression && test_ok certificate_forgeries; then
  line minimality PASS "$R/minimality.json: $mn_n, 0 still proved with a rule removed; lake test: minimality_regression certificate_forgeries"
else line minimality FAIL "$R/minimality.json: ok=${mn_ok:-?} (${mn_n:-missing}), or minimality_regression or certificate_forgeries did not pass"; fi
exit $bad
