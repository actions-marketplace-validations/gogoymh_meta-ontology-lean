#!/bin/sh
# Downloads the ohi.dev sample of bench/ohi/sample.json into bench/data/ohi:
# for each of the 18 W3C packages, the upstream original, ohi's LinkML and
# Neo4j OGS conversions and the package's license file. Pinned versions; every
# file is checked against the data/ohi/ lines of bench/SHA256SUMS. Licenses and
# attribution: bench/ohi/NOTICE.md. Not redistributed here, except the PROV-O
# fixture in bench/ohi/fixtures/prov-o.
set -eu
cd "$(dirname "$0")"
API=https://api.ohi.dev/files/packages/w3c
CFG="$(mktemp "${TMPDIR:-/tmp}/meta-ontology-fetch-ohi.XXXXXX")"
python3 -I -c '
import json, os, sys
for o in json.load(open("ohi/sample.json"))["ontologies"]:
    for f in o["files"]:
        p = "data/ohi/%s/%s" % (o["name"], f["file"])
        if not (os.path.exists(p) and os.path.getsize(p) > 0):
            print("url = \"%s/%s/%s/%s\"\noutput = \"%s\"" % (sys.argv[1], o["name"], o["version"], f["file"], p))
' "$API" > "$CFG"
[ -s "$CFG" ] && curl -fsSL -m 120 --parallel --create-dirs -K "$CFG"
rm -f "$CFG"
grep '  data/ohi/' SHA256SUMS | shasum -a 256 -c - >/dev/null || { grep '  data/ohi/' SHA256SUMS | shasum -a 256 -c - | grep -v ': OK$'; exit 1; }
