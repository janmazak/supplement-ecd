# Simple 4-regular census records and replay

The three archives in `results/` retain historical batch summaries and
no-ecd graph lists for connected simple 4-regular graphs of orders 14--16.
Their chunk records cover 88,168 graphs at order 14, 805,491 at order 15,
and 8,037,418 at order 16. The order-16 counts are 8,030,592 of index 2,
910 of index 3, and 5,916 with no ecd. These archives were produced in the
historical batch environment; they are evidence records, not outputs of the
standalone replay commands below. The historical input graph lists are not
included.

The separately generated standalone census includes order 14, so that order
has an independent replay in a different output format. There is no independent
standalone replay result included here for orders 15 or 16. Do not add the
historical and independent order-14 records together.

## Check the retained archives

From this directory, check each archive's summary, all chunk IDs and counts,
record totals, and the size and SHA-256 digest of its no-ecd graph list.

```sh
python3 -I summarize.py
```

The checker uses only Python's standard library. The archives provide chunk
coverage and aggregate counts; the original batch input files are absent, so
this check does not regenerate graphs or independently verify those inputs.

## Run the standalone census

Run these commands from the supplement root only if you intend to
regenerate and classify the full connected simple 4-regular graph class.
To check the archived results, use `summarize.py` above. Install the public
dependencies described in the
[standalone runner instructions](../../../code/census/README.md) (including
NetworkX and nauty), then build the bundled Lean checker once:

```sh
cd code/lean_package
lake build --wfail
cd ../..
```

Choose a new output directory. The first wrapper runs orders 14 and 15; the
second runs order 16 independently:

```sh
computations/lean_replay/census_through15/run.sh --output-dir census-output
computations/lean_replay/census_through15/run_order16_after15.sh --output-dir census-output
```

Each writes one compressed TSV (`simple-14.tsv.gz`, `simple-15.tsv.gz`, or
`simple-16.tsv.gz`) in that directory. After an interrupted run, repeat its
command with `--resume` and the same output directory. The order-14/15
wrapper checks the format, order and record count before skipping an
existing final output. It can start order 15 after resuming order 14.
The order-16 wrapper runs independently.
