#!/usr/bin/env bash
# Check one of the bundled lists of connected class-2 4-regular graphs.
set -euo pipefail
case "${1:-}" in
    5|7|9|10|11|12|13|14) order=$(printf '%02d' "$1") ;;
    *) echo "usage: $0 {5|7|9|10|11|12|13|14} [jobs]" >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")" && pwd)
jobs=${2:-2}
work=${WORK:-"$here/work"}
mkdir -p "$work"
out="$work/n$order"
mkdir "$out"
input="$here/inputs/d04-g03-class2.$order.g6.zst"
digest=$(awk '$1 == "input_zst_sha256" {print $2}' "$here/summary_n$order.txt")
test "$(sha256sum "$input" | cut -d' ' -f1)" = "$digest"
zstd -qd -c "$input" > "$out/base.g6"
python3 -I "$here/crosscheck_cut_networkx.py" "$here/results_n$order.tsv"
if (( $1 % 2 == 0 )); then
    python3 -I "$here/../lean_replay/replay.py" --input "$out/base.g6" \
        --bounds 2 --output "$out/class2.tsv" --jobs "$jobs"
fi
nauty-linegraphg -q < "$out/base.g6" | nauty-copyg -qg > "$out/L_all.g6"
python3 -I "$here/../lean_replay/replay.py" --input "$out/L_all.g6" \
    --bounds 3,4 --output "$out/checked.tsv" --jobs "$jobs"
python3 -I "$here/summarize_order.py" "$1" "$out"
