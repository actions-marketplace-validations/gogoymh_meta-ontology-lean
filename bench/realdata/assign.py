"""Type the ESWC 2023 things into the classes of each Conference ontology, one
ontology at a time, with a model (run once; the benchmark never calls a model).

Usage: python3 -I bench/realdata/assign.py [<bench/data>]

For each of the 7 ontologies the model sees only that ontology: the class and
property list of bench/data/summaries/<name>.txt (the same file the stored AI
proposals were written from) and the class pairs that ontology declares
disjoint. It never sees the reference alignment, another ontology, the stored
proposals or bench/crossq. Answers that name an unknown class or two disjoint
classes go back to the model once with the reason; what is still wrong after
that is dropped by rule and counted in assign/meta.json.

Writes, under bench/realdata/:
  assign/prompt.txt            the prompt template (the ontology text is named by
                               file and SHA-256: the OAEI files are not redistributed)
  assign/<name>/batch-NN.json  each request's things and the model's raw answer
  assign/<name>/repair.json    the repair request and raw answer, when needed
  assign/meta.json             model, endpoint, date, counts
  cases/<name>.json            the cases the benchmark reads: {"cases": [{"key", "type"}]}
"""
import concurrent.futures, datetime, hashlib, json, os, re, sys, time, urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "data")
ONTOS = ["cmt", "Conference", "confOf", "edas", "ekaw", "iasted", "sigkdd"]
MODEL = "MiniMax-M4"
ENDPOINT = "https://api.minimax.io/v1/chat/completions"
BATCH = 45
RDFS_SUB = "<http://www.w3.org/2000/01/rdf-schema#subClassOf>"
OWL_DISJ = "<http://www.w3.org/2002/07/owl#disjointWith>"

TEMPLATE = """Below is one ontology about conferences: its classes (name; parents; comment), its properties (name; domain -> range), and the pairs of classes it declares disjoint.

{ontology}

Below are real things of the ESWC 2023 conference, taken from DBLP and from the conference web site. For each thing, give the classes of this ontology it is an instance of, judged from the stated facts and the meaning of the classes in this ontology.
Rules:
- Use only class names from the list above, spelled exactly.
- Give every class that applies; prefer the most specific ones (superclasses may be left out).
- Use only the stated facts; do not invent facts.
- Never give two classes that are disjoint, directly or through their parents.
- If no class fits, give an empty list.
Answer with one JSON object and nothing else, mapping every key below to a list of class names, like {{"key1": ["ClassA"], "key2": []}}.

THINGS
{things}"""

REPAIR = """Your answer for the things below broke a rule of the earlier request. For each, the problem is stated. Give the corrected list of classes for each key, under the same rules, as one JSON object and nothing else.

{things}"""


def log(msg):
    print(f"[realdata] {msg}", file=sys.stderr, flush=True)


def sha256(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def local(iri):
    return re.split(r"[#/]", iri.strip("<>"))[-1]


def schema(name):
    """Named classes, parents and declared disjoint pairs of one ontology's N-Triples."""
    classes, sup, disj = set(), {}, set()
    for line in open(os.path.join(DATA, "oaei/nt", name + ".nt")):
        p = line.split(" ", 2)
        if len(p) < 3 or not p[0].startswith("<") or not p[2].startswith("<"):
            continue
        o = p[2].rsplit(" .", 1)[0].strip()
        if p[1] == "<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>" and o == "<http://www.w3.org/2002/07/owl#Class>":
            classes.add(local(p[0]))
        elif p[1] == RDFS_SUB and o.startswith("<"):
            sup.setdefault(local(p[0]), set()).add(local(o))
        elif p[1] == OWL_DISJ and o.startswith("<"):
            disj.add(tuple(sorted((local(p[0]), local(o)))))
    return classes, sup, disj


def ancestors(c, sup):
    out, todo = {c}, [c]
    while todo:
        for p in sup.get(todo.pop(), ()):
            if p not in out:
                out.add(p)
                todo.append(p)
    return out


def problems(classes_given, classes, sup, disj):
    unknown = [c for c in classes_given if c not in classes]
    known = [c for c in classes_given if c in classes]
    clash = []
    for i, a in enumerate(known):
        for b in known[i + 1:]:
            A, B = ancestors(a, sup), ancestors(b, sup)
            if any(tuple(sorted((x, y))) in disj for x in A for y in B):
                clash.append((a, b))
    return unknown, clash


def call(prompt):
    body = {"model": MODEL, "messages": [{"role": "user", "content": prompt}], "max_tokens": 32000, "temperature": 0.01}
    req = urllib.request.Request(ENDPOINT, data=json.dumps(body).encode(), method="POST",
                                 headers={"Authorization": "Bearer " + os.environ["MINIMAX_API_KEY"],
                                          "Content-Type": "application/json"})
    for attempt in range(4):
        try:
            with urllib.request.urlopen(req, timeout=600) as r:
                d = json.load(r)
            content = d["choices"][0]["message"]["content"]
            return {"id": d.get("id"), "model": d.get("model"), "usage": d.get("usage"), "content": content}
        except Exception as e:  # network or a malformed reply: try again
            log(f"model call failed ({e}); attempt {attempt + 1}")
            time.sleep(5 * (attempt + 1))
    raise RuntimeError("model call failed four times")


def parse(content):
    text = re.sub(r"<think>.*?</think>", "", content, flags=re.S)
    m = re.search(r"\{.*\}", text, re.S)
    return json.loads(m.group(0)) if m else {}


def line(e):
    return f"- key: {e['key']} | name: {e['name']} | facts: {e['description']}"


def ontology_text(name, disj):
    s = open(os.path.join(DATA, "summaries", name + ".txt")).read().rstrip()
    pairs = "\n".join(f"- {a} / {b}" for a, b in sorted(disj)) or "- (none)"
    return s + "\nDISJOINT CLASS PAIRS\n" + pairs


def one(name, ents):
    out_dir = os.path.join(HERE, "assign", name)
    os.makedirs(out_dir, exist_ok=True)
    classes, sup, disj = schema(name)
    onto = ontology_text(name, disj)
    answers = {}
    batches = [ents[i:i + BATCH] for i in range(0, len(ents), BATCH)]

    def batch(k):
        f = os.path.join(out_dir, f"batch-{k:02d}.json")
        if os.path.exists(f):
            return json.load(open(f))
        things = "\n".join(line(e) for e in batches[k])
        raw = call(TEMPLATE.format(ontology=onto, things=things))
        rec = {"keys": [e["key"] for e in batches[k]], "things": things, "answer": raw}
        with open(f, "w") as fh:
            json.dump(rec, fh, indent=1, ensure_ascii=False)
        log(f"{name}: batch {k + 1}/{len(batches)} answered")
        return rec

    with concurrent.futures.ThreadPoolExecutor(4) as ex:
        recs = list(ex.map(batch, range(len(batches))))
    for rec in recs:
        got = parse(rec["answer"]["content"])
        for k in rec["keys"]:
            v = got.get(k, [])
            answers[k] = [v] if isinstance(v, str) else list(v or [])
    missing = [e["key"] for e in ents if e["key"] not in {k for r in recs for k in parse(r["answer"]["content"])}]
    bad = {}
    for e in ents:
        unknown, clash = problems(answers[e["key"]], classes, sup, disj)
        why = [f"unknown class name {c}" for c in unknown] + [f"{a} and {b} are disjoint" for a, b in clash]
        if e["key"] in missing:
            why.append("no answer was given for this key")
        if why:
            bad[e["key"]] = why
    repaired = 0
    if bad:
        f = os.path.join(out_dir, "repair.json")
        byk = {e["key"]: e for e in ents}
        things = "\n".join(f"{line(byk[k])} | your classes: {answers[k]} | problem: {'; '.join(w)}" for k, w in bad.items())
        if os.path.exists(f):
            rec = json.load(open(f))
        else:
            prompt = TEMPLATE.format(ontology=onto, things="(see below)") + "\n\n" + REPAIR.format(things=things)
            rec = {"keys": list(bad), "things": things, "answer": call(prompt)}
            with open(f, "w") as fh:
                json.dump(rec, fh, indent=1, ensure_ascii=False)
        got = parse(rec["answer"]["content"])
        for k in bad:
            if k in got:
                v = got[k]
                answers[k] = [v] if isinstance(v, str) else list(v or [])
                repaired += 1
    # what is still wrong is dropped by rule: unknown names, and every class of a thing whose classes clash
    dropped_unknown = dropped_clash = 0
    for e in ents:
        unknown, clash = problems(answers[e["key"]], classes, sup, disj)
        if unknown:
            dropped_unknown += len(unknown)
            answers[e["key"]] = [c for c in answers[e["key"]] if c in classes]
        if clash:
            dropped_clash += 1
            answers[e["key"]] = []
    cases = [{"key": e["key"], "type": c} for e in ents for c in dict.fromkeys(answers[e["key"]])]
    os.makedirs(os.path.join(HERE, "cases"), exist_ok=True)
    with open(os.path.join(HERE, "cases", name + ".json"), "w") as fh:
        json.dump({"cases": cases}, fh, indent=1, ensure_ascii=False)
        fh.write("\n")
    typed = sum(1 for e in ents if answers[e["key"]])
    log(f"{name}: {typed}/{len(ents)} things typed, {len(cases)} cases, {len(bad)} sent back, "
        f"{dropped_unknown} unknown names and {dropped_clash} clashing things dropped")
    return {"ontology": name, "summary": f"bench/data/summaries/{name}.txt",
            "summary_sha256": sha256(os.path.join(DATA, "summaries", name + ".txt")),
            "disjoint_pairs": len(disj), "batches": len(batches), "things_typed": typed, "cases": len(cases),
            "sent_back": len(bad), "repaired": repaired, "dropped_unknown_names": dropped_unknown,
            "dropped_clashing_things": dropped_clash}


def main():
    ents = json.load(open(os.path.join(HERE, "entities.json")))["entities"]
    os.makedirs(os.path.join(HERE, "assign"), exist_ok=True)
    with open(os.path.join(HERE, "assign", "prompt.txt"), "w") as fh:
        fh.write("# The request sent for each batch. {ontology} is bench/data/summaries/<name>.txt followed by\n"
                 "# 'DISJOINT CLASS PAIRS' (the owl:disjointWith pairs of that ontology's N-Triples);\n"
                 "# {things} is the batch's lines, kept in assign/<name>/batch-NN.json.\n"
                 "# A repair request is this template with {things} = '(see below)', then:\n\n")
        fh.write(TEMPLATE + "\n\n---- repair ----\n" + REPAIR + "\n")
    with concurrent.futures.ThreadPoolExecutor(len(ONTOS)) as ex:
        rows = list(ex.map(lambda n: one(n, ents), ONTOS))
    meta = {"model": MODEL, "endpoint": ENDPOINT, "temperature": 0.01, "batch_size": BATCH,
            "date": datetime.date.today().isoformat(), "things": len(ents),
            "seen_by_the_model": "one ontology's summary and disjoint pairs, and the things; never the reference "
                                 "alignment, another ontology, bench/oaei/proposals or bench/crossq",
            "ontologies": rows}
    with open(os.path.join(HERE, "assign", "meta.json"), "w") as fh:
        json.dump(meta, fh, indent=1, ensure_ascii=False)
        fh.write("\n")


if __name__ == "__main__":
    main()
