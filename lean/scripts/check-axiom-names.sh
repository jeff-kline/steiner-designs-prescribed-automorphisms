#!/usr/bin/env bash
# Compare the full names from one direct Lean audit run. Keep repetitions.
set -euo pipefail
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -f "$tmp/want" "$tmp/got"; rmdir "$tmp"' EXIT
awk '$1 == "#print" && $2 == "axioms" {print $3}' "$1" | sort > "$tmp/want"
sed -En "s/^'(.+)' (depends on axioms:|does not depend on any axioms).*/\1/p" "$2" | sort > "$tmp/got"
if [[ ! -s "$tmp/want" ]]; then
    echo "No axiom requests found in $1" >&2
    exit 1
fi
diff -u "$tmp/want" "$tmp/got"
