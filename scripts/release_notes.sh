#!/bin/sh
# Print the CHANGELOG section for one version.
#
#   sh scripts/release_notes.sh 0.2.0
#   sh scripts/release_notes.sh v0.2.0
#
# Exits 1 when CHANGELOG.md has no section for that version.
# GitHub rejects a release body longer than 125000 characters. A longer
# section is replaced by its Highlights and a link to CHANGELOG.md.
set -eu
cd "$(dirname "$0")/.."
ver="${1:?usage: release_notes.sh <version>}"
ver="${ver#v}"
case "$ver" in
  ""|*[!0-9A-Za-z._-]*) echo "release_notes: bad version: $ver" >&2; exit 1 ;;
esac

section=$(awk -v ver="$ver" '
  $0 ~ "^## \\[" ver "\\]" { found = 1 }
  found && /^## \[/ && $0 !~ ("^## \\[" ver "\\]") { exit }
  found { print }
' CHANGELOG.md)

if [ -z "$section" ]; then
  echo "release_notes: CHANGELOG.md has no section for $ver" >&2
  exit 1
fi

# Bytes match characters in this English file. The Releases API refuses a
# body longer than 125000 characters.
limit=125000
n=$(printf '%s\n' "$section" | wc -c | tr -d ' ')
if [ "$n" -le "$limit" ]; then
  printf '%s\n' "$section"
  exit 0
fi

highlights=$(printf '%s\n' "$section" | awk '
  /^### Highlights/ { on = 1; print; next }
  /^### / { if (on) exit }
  on { print }
')
printf '%s\n\nFull notes: https://github.com/gogoymh/meta-ontology-lean/blob/v%s/CHANGELOG.md\n' "$highlights" "$ver"
