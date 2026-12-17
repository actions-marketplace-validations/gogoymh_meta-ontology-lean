#!/usr/bin/env python3
"""Keep the GitHub repository description equal to the README tagline.

The tagline is the first `### ` heading of README.md, the line under the
project name. It is the one source of truth: when it changes, the About box on
GitHub must change with it (MOL-119: the README moved to the new slogan in
MOL-47 while GitHub kept the old one).

  python3 scripts/repo_about.py            print the tagline
  python3 scripts/repo_about.py --check    exit 0 when GitHub shows the tagline,
                                           1 when it shows something else,
                                           2 when GitHub could not be read
  python3 scripts/repo_about.py --sync     set the GitHub description to the
                                           tagline (needs `gh` with admin rights)

The repository is taken from `GITHUB_REPOSITORY`, else from the `origin` remote.
It reads GitHub with `gh` when present, else the public REST API.
Not part of scripts/source-hash.sh: it reads only README.md and GitHub.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def log(msg):
    print(f"repo-about: {msg}", file=sys.stderr)


def tagline():
    with open(os.path.join(ROOT, "README.md"), encoding="utf-8") as f:
        for line in f:
            if line.startswith("### "):
                return line[4:].strip()
    raise SystemExit("repo-about: README.md has no '### ' tagline")


def repo():
    env = os.environ.get("GITHUB_REPOSITORY")
    if env:
        return env
    url = subprocess.run(["git", "-C", ROOT, "remote", "get-url", "origin"],
                         capture_output=True, text=True, check=True).stdout.strip()
    m = re.search(r"github\.com[:/]([^/]+/[^/]+?)(?:\.git)?/?$", url)
    if not m:
        raise SystemExit(f"repo-about: origin {url!r} is not a GitHub repository")
    return m.group(1)


def description(slug):
    if shutil.which("gh"):
        r = subprocess.run(["gh", "api", f"repos/{slug}", "--jq", ".description"],
                           capture_output=True, text=True)
        if r.returncode == 0:
            return r.stdout.rstrip("\n")
        log(f"gh api failed ({r.stderr.strip()}), trying the public API")
    req = urllib.request.Request(f"https://api.github.com/repos/{slug}",
                                 headers={"Accept": "application/vnd.github+json",
                                          "User-Agent": "repo-about"})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.load(resp).get("description") or ""


def main(argv):
    want = tagline()
    if len(argv) == 1:
        print(want)
        return 0
    mode = argv[1]
    slug = repo()
    if mode == "--sync":
        log(f"setting the description of {slug} to {want!r}")
        subprocess.run(["gh", "repo", "edit", slug, "--description", want], check=True)
        mode = "--check"
    if mode != "--check":
        raise SystemExit(__doc__)
    try:
        have = description(slug)
    except Exception as e:  # network or API error: say so, never pass silently
        log(f"could not read the description of {slug}: {e}")
        return 2
    if have == want:
        print(f"repo-about: GitHub description of {slug} matches the README tagline: {want!r}")
        return 0
    print(f"repo-about: STALE: GitHub description of {slug} is {have!r}, the README tagline is {want!r}; "
          "run python3 scripts/repo_about.py --sync")
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
