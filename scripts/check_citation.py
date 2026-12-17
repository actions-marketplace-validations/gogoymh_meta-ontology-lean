#!/usr/bin/env python3
"""Check the citation of this repository.

  readme    the README "Citation" section has one BibTeX entry whose author is
            exactly "Yu, Minhyeong", and no other author form (a Hangul name,
            a user id, a company) appears in the section outside URLs
  cff       CITATION.cff has exactly one author, family-names Yu and
            given-names Minhyeong, and the keys cff-version 1.2.0 needs
  match     BibTeX and CITATION.cff give the same title, version, year, URL
            and license
  selftest  a wrong author (Hangul name, user id, company, a second author,
            "Minhyeong Yu" in BibTeX) fails each check it belongs to
  all       readme, cff and match (the default)

Exit 0 when every requested check holds, 1 otherwise. Standard library only:
CITATION.cff is read with the small YAML subset it uses.
"""
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
BIBTEX_AUTHOR = "Yu, Minhyeong"
CFF_AUTHOR = {"family-names": "Yu", "given-names": "Minhyeong"}
# Author forms that must not appear: Hangul, the GitHub user id, the company.
FORBIDDEN = [
    (re.compile(r"[\u1100-\u11ff\u3130-\u318f\uac00-\ud7a3]"), "a Hangul name"),
    (re.compile(r"gogoymh", re.I), "the user id gogoymh"),
    (re.compile(r"preconquer", re.I), "the company Preconquer"),
]
URL = re.compile(r"https?://\S+")


class CitationError(Exception):
    pass


def citation_section(readme):
    m = re.search(r"^## Citation\n(.*?)(?=^## |\Z)", readme, re.M | re.S)
    if not m:
        raise CitationError("README.md has no '## Citation' section")
    return m.group(1)


def parse_bibtex(section):
    blocks = re.findall(r"^```bibtex\n(.*?)^```", section, re.M | re.S)
    if len(blocks) != 1:
        raise CitationError(f"the Citation section has {len(blocks)} bibtex blocks, expected 1")
    text = blocks[0]
    head = re.match(r"\s*@(\w+)\{([^,\s]+),", text)
    if not head:
        raise CitationError("the bibtex block does not start with @type{key,")
    fields, i = {}, head.end()
    for m in re.finditer(r"(\w+)\s*=\s*\{", text[i:]):
        start = i + m.end()
        depth, j = 1, start
        while j < len(text) and depth:
            depth += {"{": 1, "}": -1}.get(text[j], 0)
            j += 1
        if depth:
            raise CitationError(f"unbalanced braces in bibtex field {m.group(1)}")
        name = m.group(1).lower()
        if name in fields:
            raise CitationError(f"bibtex field {name} appears twice")
        fields[name] = text[start:j - 1]
    return {"type": head.group(1), "key": head.group(2), **fields}


def unquote(v):
    v = v.strip()
    if len(v) >= 2 and v[0] == v[-1] and v[0] in "\"'":
        return v[1:-1]
    return v


def parse_cff(text):
    """Top-level scalars, and lists of scalars or of flat mappings."""
    data, key, item = {}, None, None
    for raw in text.splitlines():
        line = raw.split(" #")[0].rstrip() if not raw.lstrip().startswith("#") else ""
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip())
        body = line.strip()
        if indent == 0:
            k, _, v = body.partition(":")
            key, item = k.strip(), None
            data[key] = unquote(v) if v.strip() else []
        elif body.startswith("- "):
            if not isinstance(data.get(key), list):
                raise CitationError(f"CITATION.cff: a list item under the scalar {key}")
            rest = body[2:]
            if re.match(r"^[\w-]+:\s", rest + " ") and not rest.startswith(("http:", "https:")):
                k, _, v = rest.partition(":")
                item = {k.strip(): unquote(v)}
                data[key].append(item)
            else:
                item = None
                data[key].append(unquote(rest))
        else:
            if item is None:
                raise CitationError(f"CITATION.cff: cannot read line {raw!r}")
            k, _, v = body.partition(":")
            if k.strip() in item:
                raise CitationError(f"CITATION.cff: {k.strip()} appears twice in one {key} item")
            item[k.strip()] = unquote(v)
    return data


def forbidden_in(text, where):
    plain = URL.sub("", text)
    for pat, what in FORBIDDEN:
        if pat.search(plain):
            raise CitationError(f"{where} names {what}; the only author is {BIBTEX_AUTHOR}")


def check_readme(readme):
    section = citation_section(readme)
    bib = parse_bibtex(section)
    if bib.get("author") != BIBTEX_AUTHOR:
        raise CitationError(f"BibTeX author is {bib.get('author')!r}, expected {BIBTEX_AUTHOR!r}")
    forbidden_in(section, "the README Citation section")
    return bib


def check_cff(text):
    cff = parse_cff(text)
    for k in ("cff-version", "message", "title", "authors"):
        if not cff.get(k):
            raise CitationError(f"CITATION.cff has no {k}")
    if cff["cff-version"] != "1.2.0":
        raise CitationError(f"CITATION.cff cff-version is {cff['cff-version']}, expected 1.2.0")
    authors = cff["authors"]
    if authors != [CFF_AUTHOR]:
        raise CitationError(f"CITATION.cff authors are {authors!r}, expected [{CFF_AUTHOR!r}]")
    forbidden_in(text, "CITATION.cff")
    return cff


def check_match(bib, cff):
    pairs = [
        ("title", bib.get("title"), cff.get("title")),
        ("version", bib.get("version"), cff.get("version")),
        ("year", bib.get("year"), str(cff.get("date-released", ""))[:4]),
        ("url", bib.get("url"), cff.get("repository-code")),
        ("url", bib.get("url"), cff.get("url")),
        ("license", bib.get("license"), cff.get("license")),
    ]
    for name, b, c in pairs:
        if not b or b != c:
            raise CitationError(f"BibTeX {name} {b!r} differs from CITATION.cff {c!r}")


def read(name):
    with open(os.path.join(ROOT, name), encoding="utf-8") as f:
        return f.read()


def fails(fn, *args):
    try:
        fn(*args)
    except CitationError:
        return True
    return False


def selftest(readme, cff):
    check_readme(readme)
    check_cff(cff)
    line = f"author  = {{{BIBTEX_AUTHOR}}}"
    assert line in readme, "selftest: the README author line moved"
    bad_bib = ["\uc720\ubbfc\ud615", "gogoymh", "Preconquer", "Minhyeong Yu",
               "Yu, Minhyeong and Kim, Jane"]
    for a in bad_bib:
        if not fails(check_readme, readme.replace(line, f"author  = {{{a}}}")):
            raise CitationError(f"selftest: BibTeX author {a!r} passed")
    if not fails(check_readme, readme.replace("  version = {", "  note2   = {gogoymh}\n  version = {")):
        raise CitationError("selftest: a user id in another BibTeX field passed")
    fam, giv = '  - family-names: "Yu"', '    given-names: "Minhyeong"'
    assert fam in cff and giv in cff, "selftest: the CITATION.cff author lines moved"
    bad_cff = [
        cff.replace(fam, '  - family-names: "\uc720"').replace(giv, '    given-names: "\ubbfc\ud615"'),
        cff.replace(fam + "\n" + giv, '  - name: "gogoymh"'),
        cff.replace(fam + "\n" + giv, '  - name: "Preconquer"'),
        cff.replace(giv, giv + '\n  - family-names: "Kim"\n    given-names: "Jane"'),
        cff.replace(giv, giv + '\n    alias: "gogoymh"'),
    ]
    for i, c in enumerate(bad_cff):
        if not fails(check_cff, c):
            raise CitationError(f"selftest: wrong CITATION.cff author #{i + 1} passed")
    bib, data = check_readme(readme), check_cff(cff)
    if not fails(check_match, {**bib, "version": "9.9.9"}, data):
        raise CitationError("selftest: a different version passed match")


def main(argv):
    mode = argv[1] if len(argv) > 1 else "all"
    try:
        readme, cff = read("README.md"), read("CITATION.cff") if mode != "readme" else ""
        if mode == "readme":
            check_readme(readme)
        elif mode == "cff":
            check_cff(cff)
        elif mode == "match":
            check_match(check_readme(readme), check_cff(cff))
        elif mode == "selftest":
            selftest(readme, cff)
        elif mode == "all":
            check_match(check_readme(readme), check_cff(cff))
        else:
            print(__doc__)
            return 2
    except (CitationError, OSError) as e:
        print(f"check-citation: FAIL ({mode}): {e}")
        return 1
    print(f"check-citation: OK ({mode}): author {BIBTEX_AUTHOR} in README.md and CITATION.cff")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
