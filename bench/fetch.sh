#!/bin/sh
# Downloads benchmark data that is not redistributed with this repository
# (OAEI Conference track and its reference alignment) into bench/data and
# verifies it against bench/SHA256SUMS. The public standard files used by the
# demo live in demo/vendor/ instead.
set -eu
cd "$(dirname "$0")"
mkdir -p data/oaei
get() { [ -s "$2" ] || curl -fsSL -m 120 -o "$2" "$1"; }
get https://oaei.ontologymatching.org/2023/conference/data/conference.zip data/oaei/conference.zip
get https://oaei.ontologymatching.org/2023/conference/data/reference-alignment.zip data/oaei/reference-alignment.zip
shasum -a 256 -c SHA256SUMS
rm -rf data/oaei/onto data/oaei/ref
unzip -q -o data/oaei/conference.zip -d data/oaei/onto
unzip -q -o data/oaei/reference-alignment.zip -d data/oaei/ref
echo "fetch: OAEI Conference data ready in bench/data/oaei"
