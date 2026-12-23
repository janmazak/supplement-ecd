#!/usr/bin/env bash
set -euo pipefail

if (($#)); then
    echo "Usage: $0" >&2
    exit 2
fi
here=$(cd -- "$(dirname -- "$0")" && pwd)
supplement_root=$(cd -- "$here/../.." && pwd)
results="$here/results.tsv"
replay="$supplement_root/computations/lean_replay"

# Confirm the selected order-9 and order-13 roots are in the shipped UNSAT
# replay tables, and that order 17 is exactly the shipped negative sample.
for order in 9 13; do
    source="$replay/extension_simple4/order-$(printf '%02d' "$order").tsv"
    while IFS= read -r graph; do
        awk -F '\t' -v g="$graph" '$2 == g && $5 == "UNSAT" {found=1} END {exit !found}' "$source" || {
            printf 'order-%s graph is absent from the shipped UNSAT table: %s\n' "$order" "$graph" >&2
            exit 1
        }
    done < <(awk -F '\t' -v n="$order" 'NR > 1 && $1 == n {print $2}' "$results")
done
awk -F '\t' 'NR > 1 && $1 == 17 {print $2}' "$results" |
    cmp - "$replay/order17/inputs/order17_negative_vc3.g6"

order20="$here/order20/results"
cut -f 2 "$order20/reductions.tsv" | cmp - "$order20/thesis_144.g6"

python3 -I "$supplement_root/code/reductions/verify.py" \
    --section7 "$results" \
    --order20 "$order20/reductions.tsv"
