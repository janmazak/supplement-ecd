#!/usr/bin/env python3
"""Check the circulant colourings and cycles printed in the paper."""

from collections import Counter
import json
from pathlib import Path


CERT = Path(__file__).with_name("circulant_11.json")
FIGURES = Path(__file__).with_name("figure_colourings.json")


def edge(a, b):
    return frozenset((a, b))


def circulant_edges(n, steps):
    return {
        edge(x, (x + step) % n)
        for x in range(n)
        for step in steps
    }


def verify(data):
    n = data["n"]
    assert n == 11
    graph_edges = circulant_edges(n, (1, 2, 3, 4))
    assert len(graph_edges) == 4 * n
    classes = data["classes"]
    assert len(classes) == 5
    covered = set()
    for cycles in classes:
        occupied = set()
        class_edges = set()
        for cycle in cycles:
            assert len(cycle) >= 3
            assert len(cycle) % 2 == 0
            assert len(set(cycle)) == len(cycle)
            assert all(0 <= v < n for v in cycle)
            cycle_vertices = set(cycle)
            assert occupied.isdisjoint(cycle_vertices)
            occupied.update(cycle_vertices)
            cycle_edges = {
                edge(cycle[i], cycle[(i + 1) % len(cycle)])
                for i in range(len(cycle))
            }
            assert len(cycle_edges) == len(cycle)
            assert cycle_edges <= graph_edges
            assert class_edges.isdisjoint(cycle_edges)
            class_edges.update(cycle_edges)
        assert covered.isdisjoint(class_edges)
        covered.update(class_edges)
    assert covered == graph_edges
    return len(graph_edges), [sum(len(c) for c in cls) for cls in classes]


def verify_figure_colouring(data):
    n = data["n"]
    graph_edges = circulant_edges(n, data["steps"])
    incident = [Counter() for _ in range(n)]
    covered = set()
    for u, v, label in data["edges"]:
        current = edge(u, v)
        assert current in graph_edges and current not in covered
        assert 1 <= label <= 6
        covered.add(current)
        incident[u][label] += 1
        incident[v][label] += 1
    assert covered == graph_edges
    for counts in incident:
        for label in (1, 3, 5):
            assert counts[label] == counts[label + 1] and counts[label] <= 1
    return len(covered)


def main():
    data = json.loads(CERT.read_text(encoding="ascii"))
    edge_count, class_lengths = verify(data)
    print(f"positive: verified {edge_count} distinct graph edges; class lengths {class_lengths}")

    corrupted = json.loads(json.dumps(data))
    corrupted["classes"][0][0][1] = corrupted["classes"][0][0][0]
    try:
        verify(corrupted)
    except AssertionError:
        print("negative: rejected corrupted cycle with a repeated vertex")
    else:
        raise AssertionError("corrupted certificate was accepted")

    figures = json.loads(FIGURES.read_text(encoding="ascii"))
    assert [(case["n"], case["steps"]) for case in figures] == [
        (7, [1, 2]), (9, [1, 2]), (7, [1, 3]), (9, [1, 3]), (11, [1, 3])
    ]
    for case in figures:
        count = verify_figure_colouring(case)
        print(f"{case['figure']}({case['panel']}): verified {count} coloured edges")

    first_edge = figures[0]["edges"][0]
    label = first_edge[2]
    first_edge[2] = label + 1 if label % 2 else label - 1
    try:
        verify_figure_colouring(figures[0])
    except AssertionError:
        print("negative: rejected a figure colouring with a changed edge label")
    else:
        raise AssertionError("corrupted figure colouring was accepted")


if __name__ == "__main__":
    main()
