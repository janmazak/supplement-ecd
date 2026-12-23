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
            echo "Run the standalone simple-graph census at order 16."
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
args=(simple 16 --output "$output_dir/simple-16.tsv.gz")
if ((resume)); then
    args+=(--resume)
fi
exec python3 -I "$runner" "${args[@]}"
