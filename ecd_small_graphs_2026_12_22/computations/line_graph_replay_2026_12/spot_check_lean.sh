#!/usr/bin/env bash
# Reproduce the sixteen recorded verdicts on eight line graphs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
checker="$here/../../code/lean_package/.lake/build/bin/ecd-check"
work=${WORK:-"$here/work"}
mkdir -p "$work"
out="$work/spot"
mkdir "$out"
for n in 13 14; do
    awk -F '\t' -v n="$n" 'NR>1 && $3>0 && ++k<=2 {print "cut" n, $1, $2}' "$here/results_n$n.tsv"
    awk -F '\t' -v n="$n" 'NR>1 && $3==0 && ++k<=2 {print "nocut" n, $1, $2}' "$here/results_n$n.tsv"
done > "$out/pick.txt"
test "$(wc -l < "$out/pick.txt")" -eq 8
while read -r tag idx base; do
    lg=$(printf '%s\n' "$base" | nauty-linegraphg -q | nauty-copyg -qg)
    printf '%s\n' "$lg" | nauty-showg -q -e > "$out/graph.edges"
    for k in 3 4; do
        result=$("$checker" "$out/graph.edges" "$k")
        printf '%s index=%s L=%s bound=%s verdict=%s\n' "$tag" "$idx" "$lg" "$k" "${result%%$'\n'*}"
    done
done < "$out/pick.txt" > "$out/verdicts.txt"
diff -u "$here/spot_check_lean_n13_n14.txt" "$out/verdicts.txt"
echo 'All 16 verdicts agree.'
