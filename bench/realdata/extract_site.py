"""Extract the facts of the ESWC 2023 site pages into a list (run once).

Usage: python3 -I bench/realdata/extract_site.py <dir of downloaded pages> <out.json>

The pages (https://2023.eswc-conferences.org/<page>/, saved as <page>.html) state
no license, so they stay out of the repository (bench/realdata/SOURCES has their
URLs and SHA-256). This keeps only facts: names, roles, affiliations, tracks,
sessions, events and their days. E-mail addresses are dropped.
"""
import html, json, re, sys

PAGES = ["organising-committee", "accepted-papers", "accepted-posters-and-demos", "industry-papers",
         "phd-symposium-program", "workshops-tutorials", "keynote-speakers", "program-overview",
         "best-paper-awards", "reviewer-awards-at-eswc-2023", "panel", "conference-venue", "gala-dinner-location"]


def text(d, page):
    t = open(f"{d}/{page}.html", encoding="utf-8", errors="ignore").read()
    m = re.search(r"<article.*?</article>", t, re.S)
    t = m.group(0) if m else t
    t = re.sub(r"<(script|style).*?</\1>", "", t, flags=re.S)
    t = re.sub(r"<(br|/p|/li|/h\d|/tr|/td|/th|/div)[^>]*>", "\n", t)
    t = html.unescape(re.sub(r"<[^>]+>", " ", t)).replace("\xa0", " ")
    lines = [re.sub(r"\s+", " ", x).strip() for x in t.split("\n")]
    lines = [x for x in lines if x and x not in ("Share on", "Facebook", "Twitter", "LinkedIn", "-->")]
    return lines


def norm(title):
    return re.sub(r"[^a-z0-9]", "", title.lower())


def names(s):
    s = re.sub(r"^by\s+", "", s.strip())
    parts = re.split(r",\s*|\s+and\s+|\s*&\s*", s)
    return [p.strip() for p in parts if p.strip()]


def papers_with_authors(lines, start=0, stop=None, track=None, tracks=None):
    """Title lines end with '[ pdf ...]'; the next line holds the authors."""
    out = []
    cur = track
    for i in range(start, stop if stop is not None else len(lines)):
        x = lines[i]
        if tracks and x in tracks:
            cur = tracks[x]
            continue
        m = re.match(r"(.*?)\s*\[\s*pdf\s*(?:,\s*(best [a-z ]+nominee))?\s*\]\s*$", x)
        if m:
            authors = names(lines[i + 1]) if i + 1 < len(lines) else []
            out.append({"title": m.group(1).strip(), "track": cur, "nominee": bool(m.group(2)), "authors": authors})
    return out


def committee(lines):
    roles = {"General Chair": "general chair", "Research Chair": "research track chair",
             "In-Use Chair": "in-use track chair", "Resources Chair": "resource track chair",
             "Workshop & Tutorials": "workshop and tutorial chair", "Posters & Demos": "posters and demos chair",
             "PhD Symposium": "PhD symposium chair", "Industry": "industry track chair",
             "Sponsoring": "sponsorship chair", "Project Networking": "project networking chair",
             "Web and Publicity": "web and publicity chair", "Proceedings": "proceedings chair",
             "ESWC: The Next 20 years": "chair of 'The Next 20 years' track",
             "ESWC: 20th Anniversary": "chair of the 20th anniversary programme",
             "Local Organizers": "local organizer", "PhD Student Social": "organizer of the PhD student social"}
    out = []
    role = None
    for i, x in enumerate(lines):
        if x in roles:
            role = roles[x]
            continue
        if role is None or "@" in x or x.startswith("("):
            continue
        aff = None
        for y in lines[i + 1:i + 3]:
            if y.startswith("("):
                aff = y.strip("() ").strip()
                break
        if not re.match(r"^[A-ZÀ-Ž][\w'’.\-]+(\s[\w'’.\-]+)+$", x):
            continue
        out.append({"name": x, "role": role, "affiliation": aff})
    return out


def keynotes(lines):
    out = []
    for i, x in enumerate(lines):
        m = re.match(r"^(.+?) – (.+)$", x)
        if m and i + 1 < len(lines) and not x.startswith("Bio") and len(x) < 80:
            out.append({"speaker": m.group(1).strip(), "affiliation": m.group(2).strip(), "title": lines[i + 1].strip()})
    return out


def workshops_tutorials(lines):
    ws, tut = [], []
    sect = None
    for i, x in enumerate(lines):
        if x == "Workshops":
            sect = ws
            continue
        if x == "Tutorials":
            sect = tut
            continue
        if sect is None:
            continue
        m = re.match(r"^(Organizers|Presenter)\s*:\s*(.*)$", x)
        if m:
            title = lines[i - 1]
            status = "canceled" if re.search(r"canceled", title, re.I) else "held"
            title = re.sub(r"\s*–\s*canceled\s*$", "", title, flags=re.I)
            title = re.sub(r"^Workshop:\s*", "", title)
            people = []
            body = m.group(2)
            pm = re.match(r"^([^,–]+),\s*(.+?)\s+at\s+(.+)$", body.strip())
            if m.group(1) == "Presenter" and pm:
                people.append({"name": pm.group(1).strip(), "affiliation": pm.group(3).strip(), "position": pm.group(2).strip()})
                body = ""
            for chunk in re.split(r",\s*(?=[A-ZÀ-Ž][^,–]*\s–\s)", body) if body else []:
                pm = re.match(r"^(.+?)\s+–\s+(.+)$", chunk.strip())
                if pm:
                    for n in re.split(r"\s+and\s+", pm.group(1)):
                        people.append({"name": n.strip(), "affiliation": pm.group(2).strip()})
                else:
                    pm = re.match(r"^(.+?)\s{2,}(.+)$", chunk.strip())
                    if pm:
                        people.append({"name": pm.group(1).strip(), "affiliation": pm.group(2).strip()})
            # "A – Org (Country), B Org (Country)": a name written without its dash
            fixed = []
            for x in people:
                sm = re.match(r"^(.+?\)),\s*([A-ZÀ-Ž][\w\-]+ [A-ZÀ-Ž][\w\-]+)\s+(.+)$", x["affiliation"])
                if sm:
                    fixed += [{"name": x["name"], "affiliation": sm.group(1)}, {"name": sm.group(2), "affiliation": sm.group(3)}]
                else:
                    fixed.append(x)
            sect.append({"title": title.strip(), "status": status, "people": fixed})
    return ws, tut


def program(lines):
    """Sessions of the main conference with their chairs and papers, and the
    other entries of the schedule (keynotes, breaks, social events)."""
    days = {"Day 1 – May 30th 2023": "2023-05-30", "Day 2 – May 31st 2023": "2023-05-31", "Day 3 – June 1st 2023": "2023-06-01"}
    i0 = lines.index("Main Conference", lines.index("Main Conference") + 1)
    day = None
    sessions = []
    entries = []
    cols = []
    slot = []
    tracks = {"Research", "Resource", "In-Use", "Industry"}

    def flush():
        for k, t in enumerate(slot):
            if k < len(cols):
                cols[k]["papers"].append(t)

    i = i0
    while i < len(lines):
        x = lines[i]
        if x in days:
            flush(); slot = []
            day = days[x]
            i += 1
            continue
        m = re.match(r"^(\d\d:\d\d)\s*[–-]", x) or re.match(r"^(\d\d:\d\d)$", x)
        if m and day:
            flush(); slot = []
            i += 1
            continue
        sm = re.match(r"^(Session (\w+): .+|Industry \d)$", x)
        if sm and day:
            chair = lines[i + 1] if i + 1 < len(lines) and lines[i + 1].startswith("Chair") else ""
            chairs = [c for c in re.split(r"\s*&\s*", re.sub(r"^Chairs?:\s*", "", chair)) if c]
            s = {"name": x, "day": day, "chairs": chairs, "papers": []}
            # parallel sessions are listed one after another; a gap starts a new row
            if not sessions or sessions[-1]["_end"] != i - 1:
                cols = []
            cols.append(s)
            s["_end"] = i + (1 if chair else 0)
            sessions.append(s)
            i += 2 if chair else 1
            continue
        if x in tracks and day:
            j = i + 1
            title = []
            while j < len(lines) and "[ pdf" not in lines[j]:
                title.append(lines[j]); j += 1
            if j < len(lines):
                title.append(lines[j].split("[ pdf")[0])
            slot.append({"title": " ".join(t.strip() for t in title).strip(), "track": x})
            i = j + 1
            continue
        for name in ("Welcome", "Coffee Break", "Lunch", "Minute Madness", "20th Anniversary Panel", "Town Hall",
                     "Gala Dinner", "Closing Ceremony", "Project Networking", "The Next 20 years: ESWC 2043"):
            if x == name and day:
                entries.append({"name": name, "day": day})
        km = re.match(r"^Keynote by (.+)$", x)
        if km and day:
            entries.append({"name": x, "day": day, "speaker": km.group(1).strip()})
        if x.startswith("Demos (") and day:
            entries.append({"name": "Demos", "day": day})
        if x.startswith("Posters (") and day:
            entries.append({"name": "Posters", "day": day})
        i += 1
    flush()
    for s in sessions:
        s.pop("_end", None)
    return sessions, entries


def awards(best, rev):
    out = {"best_paper": [], "reviewer": []}
    for x in best:
        m = re.match(r"^(Best [A-Za-z ]+?) (?:Award )?Winners?:\s*(.*)$", x)
        if m:
            out["best_paper"].append({"award": m.group(1).strip(), "text": m.group(2).strip()})
            if not out["best_paper"][-1]["text"]:
                out["best_paper"][-1]["text"] = None
        elif out["best_paper"] and out["best_paper"][-1]["text"] is None and " by " in x:
            out["best_paper"][-1]["text"] = x
        elif out["best_paper"] and " by " in x and not x.startswith("Congrat"):
            out["best_paper"].append({"award": out["best_paper"][-1]["award"], "text": x})
    track = None
    for x in rev:
        if x.endswith(":") and len(x) < 40:
            track = x[:-1]
            continue
        m = re.match(r"^(Best PC member|Best SPC members?|Honorary mention PC member|Best SPC member|Best Reviewer|Honerable Mentions|Special Thanks):\s*(.*)$", x)
        if m and track:
            for n in re.split(r"\s+and\s+|,\s*", m.group(2)):
                n = re.sub(r"\s*\(.*\)\s*$", "", n).strip()
                if n:
                    out["reviewer"].append({"track": track, "award": m.group(1), "name": n})
        elif track == "Posters and Demos Best Reviewers" and re.match(r"^[A-Z][\w\-]+ [\w\- ]+$", x):
            out["reviewer"].append({"track": "Posters and Demos", "award": "Best reviewer", "name": x})
    return out


def phd(lines):
    out = []
    for i, x in enumerate(lines):
        m = re.match(r"^(.*?)\s*\[\s*pdf\s*\]\s*$", x)
        if m and i + 1 < len(lines):
            out.append({"title": m.group(1).strip(), "track": "PhD Symposium", "nominee": False, "authors": [lines[i + 1].strip()]})
    keynote = None
    for i, x in enumerate(lines):
        if x == "Keynote" and i + 2 < len(lines):
            keynote = {"title": lines[i + 1], "speaker": lines[i + 2].split(",")[0].strip()}
    return out, keynote


def panel(lines):
    out = []
    for i, x in enumerate(lines):
        if i + 1 < len(lines) and lines[i + 1].startswith("http") and len(x.split()) <= 4:
            m = re.match(r"^Moderator\s*–\s*(.+)$", x)
            out.append({"name": m.group(1).strip(), "role": "moderator"} if m else {"name": x, "role": "panelist"})
    return out


def main():
    d, dst = sys.argv[1], sys.argv[2]
    L = {p: text(d, p) for p in PAGES}
    acc = L["accepted-papers"]
    papers = papers_with_authors(acc, tracks={"Research": "Research", "Resource": "Resource", "In-Use": "In-Use"})
    papers += papers_with_authors(L["accepted-posters-and-demos"], tracks={"Posters": "Poster", "Demos": "Demo"})
    papers += papers_with_authors(L["industry-papers"], track="Industry")
    phd_papers, phd_keynote = phd(L["phd-symposium-program"])
    papers += phd_papers
    ws, tut = workshops_tutorials(L["workshops-tutorials"])
    sessions, entries = program(L["program-overview"])
    out = {
        "conference": {"name": "ESWC 2023", "full_name": "The 20th Extended Semantic Web Conference",
                       "dates": "2023-05-28/2023-06-01", "workshop_days": ["2023-05-28", "2023-05-29"],
                       "main_days": ["2023-05-30", "2023-05-31", "2023-06-01"]},
        "venue": {"name": "Aldemar Knossos Royal", "kind": "hotel and conference centre", "place": "Anissaras, Hersonissos",
                  "region": "Crete", "country": "Greece"},
        "committee": committee(L["organising-committee"]),
        "papers": papers,
        "workshops": ws,
        "tutorials": tut,
        "keynotes": keynotes(L["keynote-speakers"]),
        "phd_keynote": phd_keynote,
        "panelists": panel(L["panel"]),
        "sessions": sessions,
        "schedule": entries,
        "awards": awards(L["best-paper-awards"], L["reviewer-awards-at-eswc-2023"]),
        "student_gathering": {"name": "ESWC 2023 Student-only Gathering", "day": "2023-05-29"},
        # listed only in the workshop-day grid of the program pages
        "challenges": [{"title": "First International Biochemical Knowledge Extraction Challenge (BiKE)", "day": "2023-05-28"}],
        "phd_symposium": {"name": "ESWC 2023 PhD Symposium", "day": "2023-05-29"},
    }
    with open(dst, "w") as fh:
        json.dump(out, fh, indent=1, ensure_ascii=False)
        fh.write("\n")
    print(f"[realdata] site: {len(out['committee'])} committee roles, {len(papers)} papers, {len(ws)} workshops, "
          f"{len(tut)} tutorials, {len(sessions)} sessions, {len(entries)} schedule entries", file=sys.stderr)


if __name__ == "__main__":
    main()
