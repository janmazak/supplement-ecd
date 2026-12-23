# Order-20 class-2 3-ECD classification

The two compact, front-coded graph6 lists in this directory retain the outcome
partitions of a historical fixed-bound run on 34,716,695 connected simple
4-regular class-2 graphs of order 20. The run reported a 3-ECD for 3,233,320
graphs and no 3-ECD for 31,483,375 graphs. The actual shipped filenames,
xz byte counts, xz SHA-256 digests, decoded record counts, decoded byte counts,
and decoded SHA-256 digests are recorded in `summary.tsv`.

The historical production run used eight SAT workers, chunks of 50,000
records, and no filter time limit. Its recorded run completed all 695 chunks
with zero failures and passed a full graph-record multiset check. Positive SAT
models were validated. Negative SAT answers have no proof certificates, so
the classification is only about existence of a 3-ECD. The paper's structural
argument is needed for the stronger no-ECD conclusion.

The historical production input and runtime state are not included. These
result lists do not provide enough information to reproduce a fresh full run.

To validate the shipped xz streams and their decoded checksums and record
counts without writing the expanded lists to disk, run from this directory:

```sh
set -eu
set -o pipefail
for file in \
  d04-g03-class2.20.ecd3.g6.txtfc.xz \
  d04-g03-class2.20.not_ecd3.g6.txtfc.xz
do
  xz -t "$file"
  printf '%s: xz bytes = ' "$file"
  wc -c < "$file"
  printf '%s: xz sha256 = ' "$file"
  sha256sum "$file"
  printf '%s: decoded sha256 = ' "$file"
  xz -dc "$file" | python3 -I g6codec.py fc-dec 33 --nl | sha256sum
  printf '%s: decoded records = ' "$file"
  xz -dc "$file" | python3 -I g6codec.py fc-dec 33 --nl | wc -l
done
```
