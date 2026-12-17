# /// script
# requires-python = ">=3.9"
# dependencies = ["cffconvert==2.0.0", "pyyaml>=6"]
# ///
"""Check that CITATION.cff (GitHub's "Cite this repository") and the BibTeX in the
README's Citation section name the same work, and that every value comes from the
repository: version from lakefile.toml and its git tag, release date from that tag,
year from LICENSE, license from LICENSE, URL from the git remote, author from git.

  uv run scripts/check_citation.py

The Ontology Trilogy's other chapters (ontology-anything, auto-ontology-mcp) use the
same key form (project name without separators plus the year) and title form
("<Project name>: <tagline>"), so this mirrors their citation tests.
"""
import re
import subprocess
import sys
from pathlib import Path

import yaml
from cffconvert import Citation

ROOT = Path(__file__).resolve().parent.parent
NAME = "Meta Ontology Lean"
errors = []


def check(ok, msg):
    if not ok:
        errors.append(msg)


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def git(*args):
    r = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else ""


def bibtex_fields(block):
    lines = block.strip().splitlines()
    head = re.fullmatch(r"@(\w+)\{([^,]*),", lines[0].strip())
    fields = {}
    for line in lines[1:]:
        m = re.fullmatch(r"\s*(\w+)\s*=\s*\{(.*)\},?", line)
        if m:
            fields[m.group(1)] = m.group(2)
    return (head.group(1), head.group(2)) if head else (None, None), fields


# CITATION.cff: valid against the CFF 1.2.0 schema, as cffconvert --validate checks it.
cff_text = read("CITATION.cff")
citation = Citation(cff_text)
try:
    citation.validate()
except Exception as e:  # cffconvert raises jsonschema or pykwalify errors
    errors.append(f"CITATION.cff is not valid CFF: {e}")
cff = yaml.load(cff_text, Loader=yaml.BaseLoader)  # dates stay strings

# README: one Citation section with one bibtex block.
readme = read("README.md")
check(readme.count("\n## Citation\n") == 1, "README needs exactly one '## Citation' section")
section = readme.split("\n## Citation\n", 1)[-1].split("\n## ", 1)[0]
blocks = re.findall(r"```bibtex\n(.*?)```", section, re.S)
check(len(blocks) == 1, "the Citation section needs exactly one bibtex block")
(kind, key), bib = bibtex_fields(blocks[0]) if blocks else ((None, None), {})

# The README entry and CITATION.cff say the same.
authors = " and ".join(f"{a['family-names']}, {a['given-names']}" for a in cff.get("authors", []))
check(kind == "software" and cff.get("type") == "software", "both entries are of type software")
check(bib.get("author") == authors, f"author: README {bib.get('author')!r}, CITATION.cff {authors!r}")
check(bib.get("title") == cff.get("title"), f"title: README {bib.get('title')!r}, CITATION.cff {cff.get('title')!r}")
check(bib.get("version") == cff.get("version"), f"version: README {bib.get('version')!r}, CITATION.cff {cff.get('version')!r}")
check(bib.get("license") == cff.get("license"), f"license: README {bib.get('license')!r}, CITATION.cff {cff.get('license')!r}")
check(bib.get("url") == cff.get("url") == cff.get("repository-code"),
      f"url: README {bib.get('url')!r}, CITATION.cff {cff.get('url')!r} / {cff.get('repository-code')!r}")
check(bib.get("year") == str(cff.get("date-released", ""))[:4],
      f"year: README {bib.get('year')!r}, CITATION.cff date-released {cff.get('date-released')!r}")

# cffconvert's own BibTeX of CITATION.cff agrees with the README on what it writes.
_, conv = bibtex_fields(citation.as_bibtex())
for field in ("author", "title", "url", "year"):
    check(conv.get(field) == bib.get(field), f"{field}: cffconvert writes {conv.get(field)!r}, README {bib.get(field)!r}")

# Trilogy form: key is the name without separators plus the year; title is "<name>: <tagline>".
tagline = re.search(r"^### (.+)$", readme, re.M)
check(key == NAME.replace(" ", "").lower() + bib.get("year", ""), f"BibTeX key {key!r} is not metaontologylean<year>")
check(tagline is not None and bib.get("title") == f"{NAME}: {tagline.group(1).strip()}",
      "title must be 'Meta Ontology Lean: ' plus the README tagline")
chapter = [ln for ln in section.splitlines() if "chapter II of the [Ontology Trilogy]" in ln]
check(len(chapter) == 1 and all(s in "".join(chapter) for s in ("Ontology Anything", "Auto Ontology MCP")),
      "one line says this is chapter II of the Ontology Trilogy and names the other two chapters")
check("[`CITATION.cff`](CITATION.cff)" in section, "the Citation section links CITATION.cff")

# Every value comes from the repository.
lake = re.search(r'^version\s*=\s*"([^"]+)"', read("lakefile.toml"), re.M)
check(lake is not None and cff.get("version") == lake.group(1), f"version {cff.get('version')!r} is not lakefile.toml's")
tag = f"v{cff.get('version')}"
tag_date = git("log", "-1", "--format=%cs", tag)
check(tag_date == cff.get("date-released"), f"date-released {cff.get('date-released')!r} is not the date of tag {tag} ({tag_date!r})")
license_text = read("LICENSE")
check(license_text.startswith(f"{cff.get('license')} License"), f"license {cff.get('license')!r} is not LICENSE's")
check(re.search(rf"Copyright \(c\) {re.escape(bib.get('year', '?'))}\b", license_text) is not None,
      f"year {bib.get('year')!r} is not the LICENSE copyright year")
remote = git("remote", "get-url", "origin")
m = re.fullmatch(r"(?:git@github\.com:|https://github\.com/)(.+?)(?:\.git)?", remote)
if m:
    check(cff.get("url") == f"https://github.com/{m.group(1)}", f"url {cff.get('url')!r} is not the origin remote {remote!r}")
git_authors = set(git("log", "--format=%an").splitlines())
for a in cff.get("authors", []):
    full = f"{a['given-names']} {a['family-names']}"
    check(full in git_authors, f"author {full!r} is not a commit author in git")

for e in errors:
    print("citation:", e)
if errors:
    sys.exit(1)
print(f"citation: CITATION.cff is valid CFF 1.2.0 and matches the README BibTeX ({key}, version {bib['version']})")
