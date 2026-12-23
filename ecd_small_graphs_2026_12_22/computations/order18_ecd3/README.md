# Order-18 class-2 3-ecd records

The historical run classified 401,169 connected simple class-2 4-regular
graphs. A cut vertex rules out an ecd in this class. For the remaining
graphs the run tested for a 3-ecd by SAT with the [Clasp configuration](common/clasp.json).
Positive models were checked. Negative SAT answers have no proof
certificates. The paper's structural argument is needed to conclude that
graphs without a 3-ecd have no ecd at all.

Two workers processed chunks of 50,000 records. The original input list
is not included. The following checks verify the two retained partitions
without repeating the graph generation or the SAT classification.

## Results

On 2026-11-24, the run completed all nine chunks in 2 min 39 s with
zero failures. The final multiset check passed. The
[order-18 result archive](results/order-18.tar.gz) contains both full
partitions, their counts and digests in `summary.tsv`, and the connectivity
counts in `connectivity.tsv`.

From this directory, use Bash, tar, zstd and sha256sum.

```sh
set -euo pipefail
archive=results/order-18.tar.gz
tar -xOf "$archive" connectivity.tsv
tar -xOf "$archive" summary.tsv | tail -n +2 |
while read -r outcome records digest; do
    member="d04-g03-class2.18.$outcome.g6.zst"
    test "$(tar -xOf "$archive" "$member" | sha256sum | cut -d' ' -f1)" = "$digest"
    test "$(tar -xOf "$archive" "$member" | zstd -qd -c | wc -l)" -eq "$records"
    printf '%s %s\n' "$outcome" "$records"
done
```

| 3-ecd outcome | Connectivity pair | Graphs |
|---|---|---:|
| Has a 3-ecd | (2,2) | 46,651 |
| Has a 3-ecd | (3,4) | 1 |
| Has no 3-ecd | (1,2) | 53,662 |
| Has no 3-ecd | (2,2) | 300,855 |

The connectivity pairs give vertex connectivity followed by edge
connectivity. These counts agree with the order-18 entries in Table 1.
