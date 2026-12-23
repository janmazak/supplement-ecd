# Order-19 failed-3-ecd and connectivity records

`order-19.tar.gz` contains six zstd-compressed graph6 lists. The members are
records only; there are no logs, manifests, machine paths, or private metadata.
The archive is 33 MB. Its members and decompressed record counts are:

| Member | Records | Meaning / relationship |
|---|---:|---|
| `d04-g03.19.not_ecd3.zst` | 3,207,036 | Combined failed-3-ecd collection |
| `d04-g03.19.not_ecd3.part1.zst` | 28,413 | First constituent of the combined collection |
| `d04-g03.19.not_ecd3.part2.zst` | 3,178,623 | Second constituent, described as the no-ecd collection |
| `d04-g03.19.not_ecd3.edge-connectivity-2.zst` | 3,207,036 | Byte-identical after decompression to the combined collection |
| `d04-g03.19.not_ecd3.edge-connectivity-2.vertex-connectivity-1.zst` | 432,770 | Connectivity-1 portion |
| `d04-g03.19.not_ecd3.edge-connectivity-2.vertex-connectivity-2.zst` | 2,774,266 | Connectivity-2 portion |

The two constituent lists, `part1` and `part2`, concatenate in that order to
the combined list. The connectivity portions sum to the combined count. This
collection supports the paper's order-19 failed-3-ecd count and its connectivity split.
A failed fixed-bound test alone does not establish `NO_ECD`; the broader
classification needs an independent structural argument or a complete ECD
index test. The supplied records do not include solver certificates or run
logs.

Inspect member names with `tar -tzf order-19.tar.gz`. Check all compressed
members with:

```sh
for member in $(tar -tzf order-19.tar.gz); do
  tar -xOf order-19.tar.gz "$member" | zstd -t
 done
```
