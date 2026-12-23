#!/usr/bin/env bash
set -euo pipefail

usage() {
    echo "Usage: $0 --output-dir DIR [--resume]" >&2
    exit 2
}

output_dir=
resume=0
while (($#)); do
    case $1 in
        -h|--help)
            echo "Usage: $0 --output-dir DIR [--resume]"
            echo "Run the standalone simple-graph census at orders 14 and 15."
            exit 0
            ;;
        --output-dir)
            (($# >= 2)) || usage
            output_dir=$2
            shift 2
            ;;
        --resume)
            resume=1
            shift
            ;;
        *) usage ;;
    esac
done
[[ -n "$output_dir" ]] || usage
mkdir -p -- "$output_dir"
output_dir=$(cd -- "$output_dir" && pwd)
script_dir=$(cd -- "$(dirname -- "$0")" && pwd)
supplement_root=$(cd -- "$script_dir/../../.." && pwd)
runner="$supplement_root/code/census/run.py"

for order in 14 15; do
    output="$output_dir/simple-$order.tsv.gz"
    args=(simple "$order" --output "$output")
    if ((resume)); then
        if [[ -f "$output" ]]; then
            expected=88168
            if ((order == 15)); then expected=805491; fi
            gzip -dc "$output" | awk -F '\t' -v n="$order" -v count="$expected" '
                NR == 1 { if ($1 != "graph" || $2 != "order") exit 1; next }
                NF != 6 || $2 != n { exit 1 }
                END { if (NR != count + 1) exit 1 }
            ' || { echo "Invalid existing output: $output" >&2; exit 1; }
            echo "Skipping existing order $order output: $output" >&2
            continue
        fi
        if ((order == 14)) || [[ -e "$output.partial" || -e "$output.checkpoint.json" ]]; then
            args+=(--resume)
        fi
    fi
    python3 -I "$runner" "${args[@]}"
done
