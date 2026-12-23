#!/usr/bin/env bash
# Check the line graphs of the connected 5-regular bases of order 12.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
jobs=${1:-2}
work=${WORK:-"$here/work"}
mkdir -p "$work"
out="$work/reg5_12"
mkdir "$out"
nauty-geng -q -d5 -D5 12 30:30 > "$out/all.g6"
nauty-geng -q -c -d5 -D5 12 30:30 > "$out/base.g6"
test "$(wc -l < "$out/all.g6")" -eq 7849
test "$(wc -l < "$out/base.g6")" -eq 7848
export LC_ALL=C
comm -23 <(sort "$out/all.g6") <(sort "$out/base.g6") > "$out/disconnected.g6"
test "$(cat "$out/disconnected.g6")" = 'KQhTQiiTTTIi'
nauty-linegraphg -q < "$out/base.g6" | nauty-copyg -qg > "$out/L_all.g6"
python3 -I "$here/../lean_replay/replay.py" --input "$out/L_all.g6" \
    --bounds 4 --output "$out/checked.tsv" --jobs "$jobs"
python3 -I "$here/summarize_order.py" reg5_12 "$out"
