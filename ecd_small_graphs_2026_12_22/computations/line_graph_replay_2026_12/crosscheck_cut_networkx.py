#!/usr/bin/env python3 -I
"""Independent check of the cut-vertex annotation with NetworkX.

Usage: crosscheck_cut_networkx.py RESULTS_TSV [RESULTS_TSV ...]

Each TSV has columns index, graph6_G, cut_vertices, ecd_size_L.
For each row the number of articulation points of G is
computed with NetworkX and compared with the cut_vertices value.
"""
import sys

import networkx as nx


def main():
    total = 0
    mismatches = 0
    for path in sys.argv[1:]:
        count = 0
        with open(path, encoding="ascii") as handle:
            next(handle)
            for line in handle:
                _, g6, cut, _ = line.rstrip("\n").split("\t")
                graph = nx.from_graph6_bytes(g6.encode("ascii"))
                if any(degree != 4 for _, degree in graph.degree()):
                    raise SystemExit("expected a 4-regular base: " + g6)
                if not nx.is_connected(graph):
                    raise SystemExit("disconnected base in " + path + ": " + g6)
                articulation = sum(1 for _ in nx.articulation_points(graph))
                count += 1
                if articulation != int(cut):
                    mismatches += 1
                    print("mismatch %s graph6=%s networkx=%d filter=%s" % (path, g6, articulation, cut))
        print("%s rows %d" % (path, count))
        total += count
    print("total_rows %d" % total)
    print("cut_vertex_mismatches %d" % mismatches)
    if mismatches or not total:
        raise SystemExit("cut-vertex check failed")


if __name__ == "__main__":
    main()
