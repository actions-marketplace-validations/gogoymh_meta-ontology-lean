# Measuring cross-ontology answers

MOL-146 compares the public `query` command at `cb665d8bcaad13979e2287b48e1e34863cac735d` with the finite evaluator. Both binaries used the repository's pinned Lean toolchain. The [measurements](../bench/results/query-transfer.json) include per-run counters and hashes of the control files and output.

## Reproduce

From the project root run these checks separately or use `python3 bench/query_transfer.py all`. They build the CLI. The timing check needs macOS `/usr/bin/time -l` with hardware counters.

```sh
python3 bench/query_transfer.py facts
python3 bench/query_transfer.py depth
python3 bench/query_transfer.py safety
python3 bench/query_transfer.py speed
lake build && lake test && bash scripts/audit.sh && bash scripts/verify-expansion.sh questions && git diff --check
```

The default speed check verifies the saved control input digest, checks every answer and compares the median of three fresh runs against both the paired baseline and the original 97,780,626,274 instruction reference. To rerun both versions, build the original CLI in a separate directory. Add `--record` to the last command only to replace the paired results.

```sh
base=$(mktemp -d)
git archive cb665d8bcaad13979e2287b48e1e34863cac735d | tar -x -C "$base"
(cd "$base" && lake build meta-ontology)
python3 bench/query_transfer.py all --before "$base/.lake/build/bin/meta-ontology"
```

## Observed answers

The original RDF reader made `isA`, `edge` and `attr` rules. The query evaluator looked for keys in the case index and for edges in property graph facts and case properties. It missed RDF edges, treated case literals as possible edges and returned false when its recursion counter reached zero. The new evaluator keeps the original RDF individuals before rule interning, builds local class, edge and literal indexes once per invocation, then propagates sets of keys back along the requested properties.

The Python oracle starts from each key, walks forward in a graph generated before serialization and evaluates the terminal predicate. A correct full row must have exactly the sorted keys, both counts, both count bounds and the correct existence bit. Every row below had complete key correspondence and declared complete data. The fixed six include the original three mappings, which `check` reports as matches with zero unread statements. The rows overlap, so they should be read separately.

| Fixture | Correct before | Wrong full before | Withheld before | Correct after | Wrong full or withheld after |
|---|---:|---:|---:|---:|---:|
| Author, class, rel, hop and depths 16, 17, 160 | 2 | 4 | 0 | 6 | 0 |
| RDF without cases, 9 questions in each of four syntaxes | 0 | 0 | 36 | 36 | 0 |
| Ontology Anything property graph | 8 | 1 | 0 | 9 | 0 |
| Right-nested conjunctions, depths 1 through 160 | 16 | 144 | 0 | 160 | 0 |
| Graph seed 146 | 80 | 25 | 0 | 105 | 0 |
| Holdout graph seed 987641 | 74 | 31 | 0 | 105 | 0 |
| Distinct IRIs and typed or language-tagged literals | 0 | 0 | 5 | 5 | 0 |

Depth counts a leaf as one. The tested depth range increased **10×**. Each graph seed includes a 160-step path, a 160-level relational tree, a mixed Boolean expression and 96 randomized questions. Globally increasing answer accuracy tenfold has not been demonstrated. In particular the holdout improved from 74 to 105 correct, and the speed control already had 780 correct. The four RDF formats added 36 correct answers from zero.

## Uncertain inputs

Among 21 cases with insufficient evidence or unsupported requests the old CLI reported 15 false full answers, one partial and five withheld. All 21 now have a reason and null observations. A separate seed (380723) selected 15 nonempty relation questions and removed the target edges. False full answers fell from 15 to zero, with all 15 withheld. A complete graph with no qualifying edge on either side still returns a genuine empty list. Other checks change the target in the same batch, change files across executions and require seven invalid or oversized specifications to stop with exit code 2.

## Cost of one batch

The control reads 776 rows of [EKAW case labels](../bench/realdata/cases/ekaw.json) on 540 ESWC keys. It sorts the 40 type names, renames them to `a0` through `a39` and `b0` through `b39` in two flat Turtle schemas, and supplies 40 matching decisions. One invocation asks all 780 unordered pairs as `or` with `count` and `complete`. The oracle takes the union of the original keys with either type. Both versions returned all 780 lists and counts correctly in all three runs with identical output bytes. The experiment measures answering with supplied mappings. It says nothing about discovering mappings or the speed of an arbitrary workspace.

| Median of three full invocations | Before | After |
|---|---:|---:|
| Instructions retired | 97,703,343,529 | 2,105,049,610 |
| Wall seconds | 6.10 | 0.13 |
| User / system seconds | 5.21 / 0.04 | 0.14 / 0.00 |
| Maximum resident set, bytes | 61,816,832 | 60,145,664 |

The instruction ratio was **46.414×**, leaving 2.15% of the old cost. Wall time varies with load and the system time rounds to hundredths of a second. This experiment shows no comparable memory reduction.

The repository-wide run caught all 60 injected faults and passed 128 Lean tests. Two existing acceptance goals stayed open. OAEI class mapping F1 was 0.590 against the 0.667 baseline, and the [full benchmark](../bench/results/timings.json) took 1,783 seconds against a 600-second goal. The mutation stage alone took 921 seconds. These times cover separate workloads from the query control.

## Contract and limits

- Write `class` with a class name, `and` and `or` with `left` and `right`, `rel` with `property` and `target`, or `hop` with an ordered `properties` array and `target`. An empty path is identity. `attr` takes a property and string `value` with optional `lang` or `datatype`. Use an exact term label or IRI. Supported aggregations are `select`, `count` and `exists`. The model sum lemmas require weights the observation input does not establish.
- The finite predicate covers the indexed local vocabulary. Class extension includes the existing local subclass closure. Relations and attributes use explicit assertions only. An RDF individual keeps its entire absolute IRI. A case key matches by exact string. Multiple case types can share a key. Graph entities need unique IDs and unambiguous declared string keys. Local entity IDs resolve graph edges only. Unkeyed blank nodes in relevant assertions cause withholding, including repeated blank labels across files. Held and retired graph facts stay out.
- Unknown completeness, inconsistent input, conflicting observations, missing or ambiguous mappings, unread files, unresolved imports, unsupported temporal graph facts and unbridged scope mismatches can block a transfer. A key override can only restrict inferred correspondence. A partial lower bound without a witness or upper bound with a witness has a null existence answer. The caller remains responsible for saying the inputs are complete and for any justified bridge. Both sides omitting the same fact cannot be detected from equality.
- The CLI rejects specifications above 8 MiB or the file byte limit, JSON nesting above 272, trees deeper than 256, over 4,096 terms per question or more than 10,000 questions. It caps estimated batch work at 50 million key and edge visits and answer key payload at 64 MiB (UTF-8 bytes plus four per key). It withholds on more than one million indexed input rows or over ten million estimated edge visits per query. These conservative checks can reject useful work. They do not bound the earlier workspace analysis or guarantee an external process will finish. An error exit is never an answer.
- The Lean result starts at the observation index. It gives no proof that an RDF parser implements all of OWL, that mapping decisions capture the intended meaning, or that a file contains every fact. The test fixtures exercise those interfaces only within the supported input fragments.
