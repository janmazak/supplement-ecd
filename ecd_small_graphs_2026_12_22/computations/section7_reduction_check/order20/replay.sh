#!/usr/bin/env bash
set -euo pipefail

if (($#)); then
    echo "Usage: $0" >&2
    exit 2
fi
here=$(cd -- "$(dirname -- "$0")" && pwd)
exec "$here/../replay.sh"
