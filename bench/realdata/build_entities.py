"""Build the list of real ESWC 2023 things, each with one key and a plain description.

Usage: python3 -I bench/realdata/build_entities.py

Reads bench/realdata/dblp-eswc2023.json (DBLP, CC0) and bench/realdata/site.json
(facts taken from the conference pages) and writes bench/realdata/entities.json.
The descriptions state only what the sources state, in words no ontology of the
benchmark uses on purpose; nothing here knows any ontology.
"""
import collections, difflib, json, os, re, sys, unicodedata

HERE = os.path.dirname(os.path.abspath(__file__))


def plain(s):
    s = unicodedata.normalize("NFKD", s)
    return "".join(c for c in s if not unicodedata.combining(c))


def nkey(name):
    """Name key: letters only, accents and DBLP homonym numbers dropped."""
    return re.sub(r"[^a-z]", "", plain(re.sub(r"\s\d{4}$", "", name)).lower())


def short(name):
    """First and last name only: 'Jamie P. McCusker' and 'Jamie McCusker' meet."""
    parts = plain(re.sub(r"\s\d{4}$", "", name)).replace("-", " ").split()
    return nkey(parts[0] + parts[-1]) if parts else ""


def tkey(title):
    return re.sub(r"[^a-z0-9]", "", plain(title).lower())


def slug(s):
    return re.sub(r"-+", "-", re.sub(r"[^a-z0-9]+", "-", plain(s).lower())).strip("-")


def join(xs):
    xs = list(xs)
    return xs[0] if len(xs) == 1 else ", ".join(xs[:-1]) + " and " + xs[-1]


def main():
    dblp = json.load(open(os.path.join(HERE, "dblp-eswc2023.json")))["results"]
    site = json.load(open(os.path.join(HERE, "site.json")))
    ents = collections.OrderedDict()

    def ent(key, kind, name):
        if key not in ents:
            ents[key] = {"key": key, "name": name, "_kind": kind, "_facts": []}
        return ents[key]

    # ---- DBLP: volumes, papers, people
    vols = {}
    papers = {}
    for r in dblp["publications"]:
        rec = r["rec"].replace("https://dblp.org/rec/", "")
        if r["type"].endswith("Proceedings"):
            vols[r["toc"]] = rec
            e = ent("dblp:" + rec, "volume", r["title"])
            e["_facts"].append(f"Springer, Lecture Notes in Computer Science volume {r.get('volume', '?')}")
        else:
            papers[rec] = r
    main_toc = "https://dblp.org/db/conf/esws/eswc2023"
    pid_name = {}
    authors = collections.defaultdict(list)
    for a in dblp["authors"]:
        rec = a["rec"].replace("https://dblp.org/rec/", "")
        pid = a["pid"].replace("https://dblp.org/pid/", "")
        pid_name[pid] = re.sub(r"\s\d{4}$", "", a["name"])
        authors[rec].append((int(a["ord"]), pid))
    editors = collections.defaultdict(list)
    for a in dblp["editors"]:
        rec = a["rec"].replace("https://dblp.org/rec/", "")
        pid = a["pid"].replace("https://dblp.org/pid/", "")
        pid_name[pid] = re.sub(r"\s\d{4}$", "", a["name"])
        editors[rec].append((int(a["ord"]), pid))
    by_name = {}
    by_short = collections.defaultdict(set)
    for pid, n in pid_name.items():
        by_name.setdefault(nkey(n), pid)
        by_short[short(n)].add(pid)

    def person(name):
        pid = by_name.get(nkey(name))
        if pid is None and len(by_short.get(short(name), ())) == 1:
            pid = next(iter(by_short[short(name)]))
        if pid:
            return ent("dblp:pid/" + pid, "person", pid_name[pid])
        return ent("person:" + slug(name), "person", name)

    site_papers = {tkey(p["title"]): p for p in site["papers"]}

    def close(k, keys):
        """The key of the same title written a little differently (site and proceedings)."""
        if k in keys:
            return k
        best = max(keys, key=lambda x: difflib.SequenceMatcher(None, k, x).ratio(), default=None)
        return best if best and difflib.SequenceMatcher(None, k, best).ratio() >= 0.9 else None

    site_to_rec = {}
    for rec, r in papers.items():
        main = r["toc"] == main_toc
        e = ent("dblp:" + rec, "paper", r["title"].rstrip("."))
        names = [pid_name[p] for _, p in sorted(authors[rec])]
        e["_facts"].append(f"written by {join(names)}" if names else "authors not listed")
        e["_facts"].append(("published in the main proceedings" if main else "published in the satellite-events proceedings")
                           + f" (pages {r.get('pages', '?')})")
        sk = close(tkey(r["title"].rstrip(".")), list(site_papers))
        sp = site_papers.get(sk) if sk else None
        if sp is None:  # titles that changed between the site and the proceedings: match by authors
            names_k = {nkey(n) for n in names}
            for p in site["papers"]:
                if names_k and {nkey(n) for n in p["authors"]} == names_k:
                    sp = p
                    break
        if sp:
            site_to_rec[tkey(sp["title"])] = "dblp:" + rec
            e["_track"] = sp["track"]
            e["_facts"].append({"Research": "accepted in the research track", "Resource": "accepted in the resource track",
                                "In-Use": "accepted in the in-use track", "Industry": "accepted in the industry track",
                                "Poster": "accepted as a poster", "Demo": "accepted as a demo",
                                "PhD Symposium": "accepted at the PhD symposium"}[sp["track"]])
            if sp["nominee"]:
                e["_facts"].append("nominated for a best paper award")
        for i, (_, pid) in enumerate(sorted(authors[rec])):
            p = ent("dblp:pid/" + pid, "person", pid_name[pid])
            what = (e.get("_track") or "").lower() or "paper"
            p["_facts"].append(("first author" if i == 0 else "co-author") + f" of the {what} paper \"{e['name']}\"")
    for rec, eds in editors.items():
        v = ents["dblp:" + rec]
        v["_facts"].append(f"edited by {join(pid_name[p] for _, p in sorted(eds))}")
        n = sum(1 for r in papers.values() if r["toc"] == ("https://dblp.org/db/conf/esws/" + rec.split("/")[-1].replace("2023", "eswc2023")))
        for _, pid in sorted(eds):
            ent("dblp:pid/" + pid, "person", pid_name[pid])["_facts"].append(f"editor of the proceedings volume \"{v['name']}\"")
    for toc, rec in vols.items():
        n = sum(1 for r in papers.values() if r["toc"] == toc)
        ents["dblp:" + rec]["_facts"].append(f"contains {n} papers")

    # ---- the conference, its place, tracks and topics
    c = site["conference"]
    conf = ent("eswc2023", "conference", c["name"])
    v = site["venue"]
    conf["_facts"] += [f"{c['full_name']}, held from 28 May to 1 June 2023 at {v['name']}, {v['place']}, {v['region']}, {v['country']}",
                       "workshops and tutorials on 28-29 May, main conference on 30 May - 1 June"]
    ent("place:aldemar-knossos-royal", "place", v["name"])["_facts"].append(
        f"the {v['kind']} in {v['place']}, {v['region']}, {v['country']} where ESWC 2023 took place")
    ent("place:hersonissos", "place", "Hersonissos")["_facts"].append("the town in Crete, Greece where ESWC 2023 took place")
    ent("place:crete", "place", "Crete")["_facts"].append("the Greek island where ESWC 2023 took place")
    ent("place:greece", "place", "Greece")["_facts"].append("the country where ESWC 2023 took place")
    for t, desc in [("research", "the research track of ESWC 2023 (full research papers)"),
                    ("resource", "the resource track of ESWC 2023 (papers describing datasets, ontologies and software)"),
                    ("in-use", "the in-use track of ESWC 2023 (papers on applications in use)"),
                    ("industry", "the industry track of ESWC 2023"),
                    ("posters-and-demos", "the posters and demos track of ESWC 2023"),
                    ("next-20-years", "the track 'The Next 20 years: ESWC 2043' of ESWC 2023 (vision papers)")]:
        ent("track:" + t, "track", desc.split(" (")[0])["_facts"].append(desc)
    for s in site["sessions"]:
        if ":" in s["name"]:
            topic = s["name"].split(":", 1)[1].strip()
            ent("topic:" + slug(topic), "topic", topic)["_facts"].append(
                f"a research topic of ESWC 2023, the theme of the paper session '{s['name']}'")

    # ---- people of the organisation, with their affiliations
    for m in site["committee"]:
        p = person(m["name"])
        p["_facts"].append(f"{m['role']} of ESWC 2023")
        if m["affiliation"]:
            p["_facts"].append(f"affiliated with {m['affiliation']}")
            ent("org:" + slug(m["affiliation"]), "organization", m["affiliation"])["_facts"].append(
                f"the affiliation of {m['name']}, {m['role']} of ESWC 2023")

    # ---- events
    for w in site["workshops"]:
        e = ent("event:workshop-" + slug(w["title"])[:60], "workshop", w["title"])
        e["_facts"].append("a workshop co-located with ESWC 2023 on 28-29 May 2023" if w["status"] == "held"
                           else "a workshop announced for ESWC 2023 and then canceled")
        if w["people"]:
            e["_facts"].append("organized by " + join(x["name"] for x in w["people"]))
        for x in w["people"]:
            p = person(x["name"])
            p["_facts"].append(f"organizer of the workshop \"{w['title']}\"" + (" (canceled)" if w["status"] != "held" else ""))
            if x.get("affiliation"):
                p["_facts"].append(f"affiliated with {x['affiliation']}")
    for t in site["tutorials"]:
        e = ent("event:tutorial-" + slug(t["title"])[:60], "tutorial", t["title"])
        e["_facts"].append("a tutorial co-located with ESWC 2023 on 28-29 May 2023" if t["status"] == "held"
                           else "a tutorial announced for ESWC 2023 and then canceled")
        if t["people"]:
            e["_facts"].append("given by " + join(x["name"] for x in t["people"]))
        for x in t["people"]:
            p = person(x["name"])
            p["_facts"].append(f"presenter of the tutorial \"{t['title']}\"" + (" (canceled)" if t["status"] != "held" else ""))
            if x.get("affiliation"):
                p["_facts"].append(f"affiliated with {x['affiliation']}" + (f" as {x['position']}" if x.get("position") else ""))
    for ch in site["challenges"]:
        ent("event:challenge-" + slug(ch["title"])[:60], "challenge", ch["title"])["_facts"].append(
            f"a challenge (competition) co-located with ESWC 2023, held on {ch['day']}")
    ph = site["phd_symposium"]
    ent("event:phd-symposium", "event", ph["name"])["_facts"].append(
        f"the PhD symposium of ESWC 2023 on {ph['day']}, where doctoral students presented their research plans")
    pk = site["phd_keynote"]
    e = ent("event:phd-keynote", "talk", pk["title"])
    e["_facts"].append(f"a keynote talk at the ESWC 2023 PhD symposium given by {pk['speaker']}")
    person(pk["speaker"])["_facts"].append(f"keynote speaker at the PhD symposium (\"{pk['title']}\")")
    sg = site["student_gathering"]
    ent("event:student-gathering", "social", sg["name"])["_facts"].append(
        f"an evening student-only social meet-up of ESWC 2023 on {sg['day']}")
    for k in site["keynotes"]:
        e = ent("event:keynote-" + slug(k["speaker"]), "talk", k["title"])
        day = next((x["day"] for x in site["schedule"] if x.get("speaker") == k["speaker"]), None)
        e["_facts"].append(f"a keynote talk of ESWC 2023 given by {k['speaker']} ({k['affiliation']})" + (f" on {day}" if day else ""))
        p = person(k["speaker"])
        p["_facts"].append(f"keynote speaker of ESWC 2023 (\"{k['title']}\")")
        p["_facts"].append(f"affiliated with {k['affiliation']}")
        ent("org:" + slug(k["affiliation"]), "organization", k["affiliation"])["_facts"].append(
            f"the employer of {k['speaker']}, a keynote speaker of ESWC 2023")
    for p in site["panelists"]:
        person(p["name"])["_facts"].append(f"{p['role']} of the 20th anniversary panel of ESWC 2023")
    titles = {tkey(r["title"].rstrip(".")): "dblp:" + rec for rec, r in papers.items()}
    for s in site["sessions"]:
        e = ent("event:session-" + slug(s["name"]), "session", s["name"])
        e["_facts"].append(f"a paper presentation session of the ESWC 2023 main conference on {s['day']}"
                           + (f", chaired by {join(s['chairs'])}" if s["chairs"] else "")
                           + f", with {len(s['papers'])} talks")
        for ch in s["chairs"]:
            person(ch)["_facts"].append(f"chair of the session '{s['name']}' on {s['day']}")
        for sp in s["papers"]:
            k = site_to_rec.get(close(tkey(sp["title"]), list(site_to_rec)))
            if k:
                ents[k]["_facts"].append(f"presented in the session '{s['name']}' on {s['day']}")
    seen = collections.Counter()
    words = {"Welcome": "the opening welcome of the day", "Coffee Break": "a coffee break", "Lunch": "a lunch break",
             "Minute Madness": "the minute-madness session where poster and demo authors pitch their work in one minute each",
             "20th Anniversary Panel": "a panel discussion celebrating the 20th anniversary of the conference",
             "Demos": "the demo session (live system demonstrations)",
             "Posters": "the evening poster session in the Kafenio area",
             "The Next 20 years: ESWC 2043": "the plenary session of vision papers 'The Next 20 years: ESWC 2043'",
             "Town Hall": "the community town hall meeting", "Gala Dinner": "the gala dinner (conference banquet) near the beach, starting 20:00",
             "Closing Ceremony": "the closing ceremony", "Project Networking": "a project networking session"}
    for x in site["schedule"]:
        if x["name"].startswith("Keynote by"):
            continue
        seen[(x["name"], x["day"])] += 1
        n = seen[(x["name"], x["day"])]
        key = f"event:{slug(x['name'])}-{x['day']}" + (f"-{n}" if n > 1 else "")
        e = ent(key, "schedule", x["name"])
        e["_facts"].append(f"{words[x['name']]}, in the ESWC 2023 main conference programme on {x['day']}")

    # ---- awards and reviewers
    for a in site["awards"]["best_paper"]:
        if not a["text"]:
            continue
        t = a["text"].rsplit(" by ", 1)[0]
        k = site_to_rec.get(close(tkey(t), list(site_to_rec)))
        if k:
            ents[k]["_facts"].append(f"won the {a['award']} award of ESWC 2023")
    for r in site["awards"]["reviewer"]:
        p = person(r["name"])
        role = "senior program committee member" if "SPC" in r["award"] else "program committee member (reviewer)"
        p["_facts"].append(f"{role} of the {r['track'].replace(' Track', '')} track, mentioned in the reviewer awards ({r['award']})")

    out = []
    for e in ents.values():
        facts = list(dict.fromkeys(e["_facts"]))
        out.append({"key": e["key"], "name": e["name"], "description": "; ".join(facts)})
    with open(os.path.join(HERE, "entities.json"), "w") as fh:
        json.dump({"source": "bench/realdata/dblp-eswc2023.json and bench/realdata/site.json (see SOURCES)",
                   "entities": out}, fh, indent=1, ensure_ascii=False)
        fh.write("\n")
    kinds = collections.Counter(e["_kind"] for e in ents.values())
    print(f"[realdata] {len(out)} entities: {dict(kinds)}", file=sys.stderr)


if __name__ == "__main__":
    main()
