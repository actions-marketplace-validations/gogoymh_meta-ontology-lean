# /// script
# requires-python = ">=3.9"
# dependencies = ["cffconvert==2.0.0"]
# ///
"""Check the citation of this repository: CITATION.cff (GitHub's "Cite this
repository") and the BibTeX in the README's Citation section.

  python3 scripts/check_citation.py <mode>      (readme, cff, match, selftest, repo)
  uv run scripts/check_citation.py              (all, with cffconvert)

  readme    the README has one Citation section with one BibTeX entry whose
            author is exactly "Yu, Minhyeong", and no other author form (a
            Hangul name, the user id, the company) appears in it outside URLs
  cff       CITATION.cff has the keys CFF 1.2.0 needs and exactly one author,
            family-names Yu and given-names Minhyeong, and no other author form
  match     readme and cff, and both name the same work (type, author, title,
            version, year, URL, license) in the Ontology Trilogy form: key is
            the name without separators plus the year, title is
            "<Project name>: <README tagline>", one line names chapter II
  selftest  a wrong author (Hangul name, user id, company, a second author,
            "Minhyeong Yu" in BibTeX) or a different version fails
  repo      every value comes from the repository: version from lakefile.toml
            and its git tag, release date from that tag, year and license from
            LICENSE, URL from the origin remote, author from the git log (needs
            the tags and history, so CI's shallow checkout skips it)
  all       match and repo, and cffconvert validates CITATION.cff and writes the
            same author, title, URL and year (the default; run it with uv run)

The Ontology Trilogy's other chapters (ontology-anything, auto-ontology-mcp) use
the same key and title form. Exit 0 when every requested check holds, 1
otherwise. Every mode but all uses the standard library only.
"""
import os
import re
import subprocess
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
NAME = "Meta Ontology Lean"
BIBTEX_AUTHOR = "Yu, Minhyeong"
CFF_AUTHOR = {"family-names": "Yu", "given-names": "Minhyeong"}
# Author forms that must not appear: Hangul, the GitHub user id, the company.
FORBIDDEN = [
    (re.compile(r"[\u1100-\u11ff\u3130-\u318f\uac00-\ud7a3]"), "a Hangul name"),
    (re.compile(r"gogoymh", re.I), "the user id gogoymh"),
    (re.compile(r"preconquer", re.I), "the company Preconquer"),
]
URL = re.compile(r"https?://[^\s)\]>]+")


class CitationError(Exception):
    pass


def require(ok, msg):
    if not ok:
        raise CitationError(msg)


def read(name):
    with open(os.path.join(ROOT, name), encoding="utf-8") as f:
        return f.read()


def git(*args):
    r = subprocess.run(["git", "-C", ROOT, *args], capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else ""


def citation_section(readme):
    found = re.findall(r"^## Citation\n(.*?)(?=^## |\Z)", readme, re.M | re.S)
    require(len(found) == 1, f"README.md has {len(found)} '## Citation' sections, expected 1")
    return found[0]


def parse_bibtex(text):
    head = re.match(r"\s*@(\w+)\{([^,\s]+),", text)
    require(head is not None, "the bibtex block does not start with @type{key,")
    fields, i = {}, head.end()
    for m in re.finditer(r"(\w+)\s*=\s*\{", text[i:]):
        start = i + m.end()
        depth, j = 1, start
        while j < len(text) and depth:
            depth += {"{": 1, "}": -1}.get(text[j], 0)
            j += 1
        require(depth == 0, f"unbalanced braces in bibtex field {m.group(1)}")
        name = m.group(1).lower()
        require(name not in fields, f"bibtex field {name} appears twice")
        fields[name] = text[start:j - 1]
    return head.group(1), head.group(2), fields


def readme_bibtex(section):
    blocks = re.findall(r"^```bibtex\n(.*?)^```", section, re.M | re.S)
    require(len(blocks) == 1, f"the Citation section has {len(blocks)} bibtex blocks, expected 1")
    return parse_bibtex(blocks[0])


def unquote(v):
    v = v.strip()
    if len(v) >= 2 and v[0] == v[-1] and v[0] in "\"'":
        return v[1:-1]
    return v


def parse_cff(text):
    """The YAML subset CITATION.cff uses: top-level scalars, and lists of
    scalars or of flat mappings. Values stay strings, dates included."""
    data, key, item = {}, None, None
    for raw in text.splitlines():
        if not raw.strip() or raw.lstrip().startswith("#"):
            continue
        indent = len(raw) - len(raw.lstrip())
        body = raw.strip()
        if indent == 0:
            k, sep, v = body.partition(":")
            require(sep == ":", f"CITATION.cff: cannot read line {raw!r}")
            key, item = k.strip(), None
            require(key not in data, f"CITATION.cff: {key} appears twice")
            data[key] = unquote(v) if v.strip() else []
        elif body.startswith("- "):
            require(isinstance(data.get(key), list), f"CITATION.cff: a list item under the scalar {key}")
            rest = body[2:]
            if re.match(r"^[\w-]+:(\s|$)", rest):
                k, _, v = rest.partition(":")
                item = {k.strip(): unquote(v)}
                data[key].append(item)
            else:
                item = None
                data[key].append(unquote(rest))
        else:
            require(item is not None, f"CITATION.cff: cannot read line {raw!r}")
            k, _, v = body.partition(":")
            require(k.strip() not in item, f"CITATION.cff: {k.strip()} appears twice in one {key} item")
            item[k.strip()] = unquote(v)
    return data


def no_other_author(text, where):
    plain = URL.sub("", text)
    for pat, what in FORBIDDEN:
        require(not pat.search(plain), f"{where} names {what}; the only author is {BIBTEX_AUTHOR}")


def check_readme(readme):
    section = citation_section(readme)
    kind, key, bib = readme_bibtex(section)
    require(bib.get("author") == BIBTEX_AUTHOR,
            f"BibTeX author is {bib.get('author')!r}, expected {BIBTEX_AUTHOR!r}")
    no_other_author(section, "the README Citation section")
    return section, kind, key, bib


def check_cff(text):
    cff = parse_cff(text)
    for k in ("cff-version", "message", "title", "authors"):
        require(bool(cff.get(k)), f"CITATION.cff has no {k}")
    require(cff["cff-version"] == "1.2.0", f"CITATION.cff cff-version is {cff['cff-version']}, expected 1.2.0")
    require(cff["authors"] == [CFF_AUTHOR],
            f"CITATION.cff authors are {cff['authors']!r}, expected [{CFF_AUTHOR!r}]")
    no_other_author(text, "CITATION.cff")
    return cff


def check_match(readme, cff_text):
    section, kind, key, bib = check_readme(readme)
    cff = check_cff(cff_text)
    authors = " and ".join(f"{a['family-names']}, {a['given-names']}" for a in cff["authors"])
    require(kind == "software" and cff.get("type") == "software", "both entries must be of type software")
    pairs = [
        ("author", bib.get("author"), authors),
        ("title", bib.get("title"), cff.get("title")),
        ("version", bib.get("version"), cff.get("version")),
        ("year", bib.get("year"), str(cff.get("date-released", ""))[:4]),
        ("url", bib.get("url"), cff.get("url")),
        ("url", bib.get("url"), cff.get("repository-code")),
        ("license", bib.get("license"), cff.get("license")),
    ]
    for name, b, c in pairs:
        require(bool(b) and b == c, f"{name}: README {b!r}, CITATION.cff {c!r}")
    # Trilogy form.
    require(key == NAME.replace(" ", "").lower() + bib.get("year", ""),
            f"BibTeX key {key!r} is not metaontologylean<year>")
    tagline = re.search(r"^### (.+)$", readme, re.M)
    require(tagline is not None and bib.get("title") == f"{NAME}: {tagline.group(1).strip()}",
            "title must be 'Meta Ontology Lean: ' plus the README tagline")
    chapter = [ln for ln in section.splitlines() if "chapter II of the [Ontology Trilogy]" in ln]
    require(len(chapter) == 1 and all(s in chapter[0] for s in ("Ontology Anything", "Auto Ontology MCP")),
            "one line must say this is chapter II of the Ontology Trilogy and name the other two chapters")
    require("[`CITATION.cff`](CITATION.cff)" in section, "the Citation section must link CITATION.cff")
    return bib, cff


def check_repo(bib, cff):
    lake = re.search(r'^version\s*=\s*"([^"]+)"', read("lakefile.toml"), re.M)
    require(lake is not None and cff.get("version") == lake.group(1),
            f"version {cff.get('version')!r} is not lakefile.toml's")
    tag = f"v{cff.get('version')}"
    tag_date = git("log", "-1", "--format=%cs", tag)
    require(tag_date == cff.get("date-released"),
            f"date-released {cff.get('date-released')!r} is not the date of tag {tag} ({tag_date!r})")
    license_text = read("LICENSE")
    require(license_text.startswith(f"{cff.get('license')} License"), f"license {cff.get('license')!r} is not LICENSE's")
    require(re.search(rf"Copyright \(c\) {re.escape(bib.get('year', '?'))}\b", license_text) is not None,
            f"year {bib.get('year')!r} is not the LICENSE copyright year")
    remote = git("remote", "get-url", "origin")
    m = re.fullmatch(r"(?:git@github\.com:|https://github\.com/)(.+?)(?:\.git)?", remote)
    if m:
        require(cff.get("url") == f"https://github.com/{m.group(1)}",
                f"url {cff.get('url')!r} is not the origin remote {remote!r}")
    git_authors = set(git("log", "--format=%an").splitlines())
    for a in cff["authors"]:
        full = f"{a['given-names']} {a['family-names']}"
        require(full in git_authors, f"author {full!r} is not a commit author in git")


def check_cffconvert(cff_text, bib):
    try:
        from cffconvert import Citation
    except ImportError:
        raise CitationError("cffconvert is missing: run uv run scripts/check_citation.py")
    citation = Citation(cff_text)
    try:
        citation.validate()
    except Exception as e:  # cffconvert raises jsonschema or pykwalify errors
        raise CitationError(f"CITATION.cff is not valid CFF: {e}")
    _, _, conv = parse_bibtex(citation.as_bibtex())
    for field in ("author", "title", "url", "year"):
        require(conv.get(field) == bib.get(field),
                f"{field}: cffconvert writes {conv.get(field)!r}, README {bib.get(field)!r}")


def fails(fn, *args):
    try:
        fn(*args)
    except CitationError:
        return True
    return False


def selftest(readme, cff):
    check_match(readme, cff)
    line = f"author  = {{{BIBTEX_AUTHOR}}}"
    require(line in readme, "selftest: the README author line moved")
    for a in ["\uc720\ubbfc\ud615", "gogoymh", "Preconquer", "Minhyeong Yu", "Yu, Minhyeong and Kim, Jane"]:
        require(fails(check_readme, readme.replace(line, f"author  = {{{a}}}")), f"selftest: BibTeX author {a!r} passed")
    require(fails(check_readme, readme.replace("  version = {", "  note    = {gogoymh}\n  version = {", 1)),
            "selftest: a user id in another BibTeX field passed")
    fam, giv = '  - family-names: "Yu"', '    given-names: "Minhyeong"'
    require(fam in cff and giv in cff, "selftest: the CITATION.cff author lines moved")
    bad_cff = [
        cff.replace(fam, '  - family-names: "\uc720"').replace(giv, '    given-names: "\ubbfc\ud615"'),
        cff.replace(fam + "\n" + giv, '  - name: "gogoymh"'),
        cff.replace(fam + "\n" + giv, '  - name: "Preconquer"'),
        cff.replace(giv, giv + '\n  - family-names: "Kim"\n    given-names: "Jane"'),
        cff.replace(giv, giv + '\n    alias: "gogoymh"'),
    ]
    for i, c in enumerate(bad_cff):
        require(fails(check_cff, c), f"selftest: wrong CITATION.cff author #{i + 1} passed")
    require(fails(check_match, readme.replace("  version = {", "  version = {9.", 1), cff),
            "selftest: a different version passed match")


def main(argv):
    mode = argv[1] if len(argv) > 1 else "all"
    try:
        readme, cff = read("README.md"), read("CITATION.cff") if mode != "readme" else ""
        if mode == "readme":
            check_readme(readme)
        elif mode == "cff":
            check_cff(cff)
        elif mode == "match":
            check_match(readme, cff)
        elif mode == "selftest":
            selftest(readme, cff)
        elif mode == "repo":
            check_repo(*check_match(readme, cff))
        elif mode == "all":
            bib, data = check_match(readme, cff)
            check_repo(bib, data)
            check_cffconvert(cff, bib)
        else:
            print(__doc__)
            return 2
    except (CitationError, OSError) as e:
        print(f"citation: FAIL ({mode}): {e}")
        return 1
    print(f"citation: OK ({mode}): author {BIBTEX_AUTHOR} in README.md and CITATION.cff")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
