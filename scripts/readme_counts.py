#!/usr/bin/env python3
"""Keeps the theorem counts of README.md equal to the source.

  python3 scripts/readme_counts.py           rewrite the counts in README.md
  python3 scripts/readme_counts.py --check   exit 0 only when README.md is current

Counted from the source, never typed by hand:
  library   `theorem` declarations under MetaOntology/ (comments and strings skipped)
  audited   representative theorems scripts/audit.sh prints the axioms of: `judge` ones,
            closed-world ones (`CW.` prefix), cache ones (`Memo.` prefix) and
            match rule ones (`MatchRule.` prefix) and data rule ones (`DataRule.` prefix);
            each must be a row of a table under
            "## What Lean proves"
  files     Lean files outside experiments/, as scripts/audit.sh counts them
  generated the demo and closed-world kernel proofs of bench/results/audit.txt

The badge and every sentence below carry these numbers; a number written as a
word before "theorems" is refused, so a new count cannot slip in unsynced.
Standard library only. scripts/source-hash.sh leaves this file out: it reads the
README and changes no result in bench/results/.
"""
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
README = os.path.join(ROOT, "README.md")
CHAR = re.compile(r"'(?:\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^'\\\n])'")


def log(msg):
    print(f"readme-counts: {msg}")


def lean_code(text):
    """The text without comments (nested `/- -/`, `--`) and string or char literals."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth:
            if two == "/-":
                depth, i = depth + 1, i + 2
            elif two == "-/":
                depth, i = depth - 1, i + 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif two == "/-":
            depth, i = 1, i + 2
        elif two == "--":
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text[i] == "'" and not (i and (text[i - 1].isalnum() or text[i - 1] in "_'.!?")) \
                and (m := CHAR.match(text, i)):
            out.append("' '")
            i = m.end()
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append('""')
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def library_theorems():
    total = 0
    for d, dirs, files in os.walk(os.path.join(ROOT, "MetaOntology")):
        dirs.sort()
        for f in sorted(files):
            if f.endswith(".lean"):
                with open(os.path.join(d, f), encoding="utf-8") as h:
                    total += len(re.findall(r"(?<![\w.'])theorem(?![\w'])", lean_code(h.read())))
    return total


def audited_theorems():
    with open(os.path.join(ROOT, "scripts", "audit.sh"), encoding="utf-8") as h:
        m = re.search(r"for t in ([^;]+); do\s*\n\s*echo \"#print axioms \$t\"", h.read())
    if not m:
        sys.exit("readme-counts: no `for t in ...; do echo \"#print axioms $t\"` list in scripts/audit.sh")
    names = m.group(1).split()
    return ([x for x in names if not x.startswith(("CW.", "Memo.", "MatchRule.", "DataRule."))],
            [x[3:] for x in names if x.startswith("CW.")],
            [x[5:] for x in names if x.startswith("Memo.")],
            [x[10:] for x in names if x.startswith("MatchRule.")],
            [x[9:] for x in names if x.startswith("DataRule.")])


def lean_files():
    try:
        out = subprocess.run(["git", "ls-files", "--cached", "--others", "--exclude-standard", "*.lean"],
                             cwd=ROOT, capture_output=True, text=True, check=True).stdout.split()
    except (OSError, subprocess.CalledProcessError):
        sys.exit("readme-counts: git ls-files failed; run inside the repository")
    return sum(1 for f in out if not f.startswith("experiments/"))


def generated_proofs():
    path = os.path.join(ROOT, "bench", "results", "audit.txt")
    with open(path, encoding="utf-8") as h:
        text = h.read()
    demo = re.search(r"^audit: (\d+) generated kernel proofs of the demo checked", text, re.M)
    cw = re.search(r"^audit: (\d+) generated kernel proofs of Tests/data/closed-world checked", text, re.M)
    if not (demo and cw):
        sys.exit("readme-counts: bench/results/audit.txt lacks the generated kernel proof lines; run sh scripts/bench.sh")
    return int(demo.group(1)), int(cw.group(1))


def section(text, title):
    m = re.search(rf"^## {re.escape(title)}\n(.*?)(?=^## )", text, re.M | re.S)
    return m.group(1) if m else ""


def expected(text):
    """README.md with every managed number set, and the problems a rewrite cannot fix."""
    core, cw, memo, mr, dr = audited_theorems()
    lib, files = library_theorems(), lean_files()
    demo, cwp = generated_proofs()
    audited = len(core) + len(cw) + len(memo) + len(mr) + len(dr)
    log(f"source-written library theorems {lib} (compiler-generated excluded), representative {audited} (judge {len(core)}, closed world {len(cw)}, cache {len(memo)}, "
        f"match rule {len(mr)}, data rule {len(dr)}), "
        f"Lean files {files}, generated {demo} demo + {cwp} closed world")
    # (pattern with one number group, value): each must match at least once
    rules = [
        (r"Kernel_Proofs-(\d+)_Theorems", lib),
        (r"Kernel Proofs: (\d+) Theorems", lib),
        (r"\*\*(\d+)\*\* source-written theorems are proved with zero `sorry`", lib),
        (r"with zero `sorry`\. The \*\*(\d+)\*\* examples", audited),
        (r"\*\*(\d+)\*\* theorems about it are proved once", len(core)),
        (r"proves the check exact in \*\*(\d+)\*\* theorems", len(cw)),
        (r"\*\*(\d+)\*\* representative theorems \(", audited),
        (r"representative theorems \(\*\*(\d+)\*\* about the judge", len(core)),
        (r"about the judge, \*\*(\d+)\*\* about the closed-world check", len(cw)),
        (r"about the closed-world check, \*\*(\d+)\*\* about reusing results, ", len(memo)),
        (r"about reusing results, \*\*(\d+)\*\* about the 'match' rule, ", len(mr)),
        (r"about the 'match' rule, \*\*(\d+)\*\* about the data rule\)", len(dr)),
        (r"proves the data rule in \*\*(\d+)\*\* theorems", len(dr)),
        (r"the reuse safe in \*\*(\d+)\*\* theorems", len(memo)),
        (r"proves its guarantees in \*\*(\d+)\*\* theorems", len(mr)),
        (r"out of \*\*(\d+)\*\* proved in the library", lib),
        (r"\*\*(\d+)\*\* demo and \*\*\d+\*\* closed-world kernel proofs", demo),
        (r"\*\*\d+\*\* demo and \*\*(\d+)\*\* closed-world kernel proofs", cwp),
        (r"across \*\*(\d+)\*\* Lean files", files),
    ]
    problems = []
    for pat, val in rules:
        found = list(re.finditer(pat, text))
        if not found:
            problems.append(f"README.md no longer has /{pat}/: put the sentence back or change this script")
        for m in reversed(found):
            text = text[:m.start(1)] + str(val) + text[m.end(1):]
    words = r"one|two|three|four|five|six|seven|eight|nine|ten|eleven|twelve|thirteen|fourteen|fifteen|sixteen|seventeen|eighteen|nineteen|(?:twenty|thirty|forty|fifty|sixty|seventy|eighty|ninety)(?:-[a-z]+)?"
    for m in re.finditer(rf"\b({words})\s+(?:\w+\s+)?theorems\b", text, re.I):
        problems.append(f"README.md writes a count as a word ('{m.group(0)}'): use a number this script manages")
    rows = set(re.findall(r"^\| `([\w.']+)` \|", section(text, "What Lean proves"), re.M))
    for name in core + cw + memo + mr + dr:
        if name not in rows:
            problems.append(f"'{name}' is audited by scripts/audit.sh but has no row under '## What Lean proves'")
    for name in sorted(rows - set(core + cw + memo + mr + dr)):
        problems.append(f"'{name}' has a row under '## What Lean proves' but scripts/audit.sh does not audit it")
    return text, problems


def main():
    check = sys.argv[1:] == ["--check"]
    if sys.argv[1:] not in ([], ["--check"]):
        sys.exit(__doc__)
    with open(README, encoding="utf-8") as h:
        text = h.read()
    new, problems = expected(text)
    for p in problems:
        log(p)
    if new != text:
        if check:
            changed = sum(a != b for a, b in zip(text.splitlines(), new.splitlines()))
            log(f"README.md is behind the source on {changed} line(s); run python3 scripts/readme_counts.py")
            return 1
        with open(README, "w", encoding="utf-8") as h:
            h.write(new)
        log("README.md updated")
    if problems:
        return 1
    log("README.md counts match the source")
    return 0


if __name__ == "__main__":
    sys.exit(main())
