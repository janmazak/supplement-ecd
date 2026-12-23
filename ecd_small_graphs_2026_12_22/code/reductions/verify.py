#!/usr/bin/env python3
"""Verify the retained 4-regular ECD reduction certificates."""

from __future__ import annotations

import argparse
import csv
from dataclasses import dataclass
import re
from pathlib import Path

import networkx as nx


class Invalid(ValueError):
    pass


@dataclass
class Node:
    kind: str
    data: object = None
    children: list[Node] | None = None


class Parser:
    def __init__(self, text: str):
        self.text = text
        self.pos = 0

    def take(self, pattern: str) -> str:
        match = re.match(pattern, self.text[self.pos:])
        if not match:
            raise Invalid(f"malformed certificate near {self.text[self.pos:self.pos + 50]!r}")
        self.pos += match.end()
        return match.group()

    def integer(self) -> int:
        return int(self.take(r"[0-9]+"))

    def node(self) -> Node:
        if self.text.startswith("loop", self.pos):
            self.pos += 4
            return Node("loop")
        if self.text.startswith("K5", self.pos):
            self.pos += 2
            return Node("K5")
        if self.text.startswith("cut vertex ", self.pos):
            self.pos += len("cut vertex ")
            return Node("cut", self.integer())
        if self.text.startswith("component {", self.pos):
            self.pos += len("component {")
            vertices = self.integer_list("}")
            self.expect("(")
            child = self.node()
            self.expect(")")
            return Node("component", vertices, [child])
        if self.text.startswith("2-edge cut {", self.pos):
            self.pos += len("2-edge cut {")
            vertices = self.integer_list("}")
            self.expect("(")
            child = self.node()
            self.expect(")")
            return Node("edge_cut", vertices, [child])
        if self.text.startswith("K4(", self.pos):
            self.pos += 3
            marks = []
            for _ in range(4):
                a = self.integer()
                self.expect("-")
                b = self.integer()
                marks.append((a, b))
                self.take(r"\s+")
            children = []
            for _ in range(3):
                self.expect("[")
                children.append(self.node())
                self.expect("]")
            self.expect(")")
            return Node("K4", marks, children)
        raise Invalid(f"unknown reduction node near {self.text[self.pos:self.pos + 50]!r}")

    def integer_list(self, closing: str) -> set[int]:
        values = {self.integer()}
        while self.text.startswith(",", self.pos):
            self.pos += 1
            value = self.integer()
            if value in values:
                raise Invalid("duplicate vertex in set")
            values.add(value)
        self.expect(closing)
        return values

    def expect(self, value: str) -> None:
        if not self.text.startswith(value, self.pos):
            raise Invalid(f"expected {value!r} near {self.text[self.pos:self.pos + 50]!r}")
        self.pos += len(value)

    def parse(self) -> Node:
        root = self.node()
        if self.pos != len(self.text):
            raise Invalid(f"trailing certificate text {self.text[self.pos:]!r}")
        return root


def graph6(text: str) -> nx.MultiGraph:
    if not text or any(not "?" <= char <= "~" for char in text):
        raise Invalid("invalid graph6 record characters")
    try:
        simple = nx.from_graph6_bytes(text.encode("ascii"))
    except (UnicodeEncodeError, ValueError) as error:
        raise Invalid(f"invalid graph6 record: {error}") from error
    return nx.MultiGraph(simple)


def regular_four(graph: nx.MultiGraph) -> None:
    if any(degree != 4 for _, degree in graph.degree()):
        raise Invalid("reduction input is not 4-regular")


def induced(graph: nx.MultiGraph, vertices: set[int]) -> nx.MultiGraph:
    return nx.MultiGraph(graph.subgraph(vertices).copy())


def verify(graph: nx.MultiGraph, cert: Node) -> None:
    regular_four(graph)
    if cert.kind == "loop":
        if not nx.number_of_selfloops(graph):
            raise Invalid("loop leaf has no loop")
        return
    if cert.kind == "K5":
        if graph.number_of_nodes() != 5 or graph.number_of_edges() != 10 or not nx.is_isomorphic(nx.Graph(graph), nx.complete_graph(5)):
            raise Invalid("K5 leaf does not have simple complete-graph structure")
        return
    if cert.kind == "cut":
        vertex = cert.data
        simple = nx.Graph(graph)
        if not nx.is_connected(simple) or vertex not in set(nx.articulation_points(simple)):
            raise Invalid("recorded cut vertex is not an articulation point")
        return
    if cert.kind == "component":
        vertices = cert.data
        if not vertices <= set(graph) or not vertices or len(list(nx.connected_components(nx.Graph(graph)))) < 2:
            raise Invalid("invalid component selection")
        actual = next((part for part in nx.connected_components(nx.Graph(graph)) if part == vertices), None)
        if actual is None:
            raise Invalid("selected vertices do not form an entire connected component")
        verify(induced(graph, vertices), cert.children[0])
        return
    if cert.kind == "edge_cut":
        side = cert.data
        if not side or not side < set(graph):
            raise Invalid("edge-cut side must be nonempty and proper")
        crossing = [(u, v, key) for u, v, key in graph.edges(keys=True) if (u in side) != (v in side)]
        if len(crossing) != 2:
            raise Invalid(f"recorded partition has {len(crossing)} crossing edges, expected 2")
        if not (nx.is_connected(graph.subgraph(side)) and nx.is_connected(graph.subgraph(set(graph) - side))):
            raise Invalid("the cut sides must be connected")
        ends = [[], []]
        for u, v, _ in crossing:
            ends[0].append(u if u in side else v)
            ends[1].append(v if u in side else u)
        if any(len(set(pair)) != 2 for pair in ends):
            raise Invalid("2-edge cut is not proper")
        child_graph = induced(graph, side)
        child_graph.add_edge(*ends[0])
        if any(degree != 4 for _, degree in child_graph.degree()):
            raise Invalid("2-edge closure is not 4-regular")
        if child_graph.number_of_edges() % 2:
            raise Invalid("2-edge closure has odd size")
        verify(child_graph, cert.children[0])
        return
    if cert.kind == "K4":
        marks = cert.data
        inner = [a for a, _ in marks]
        outside = [b for _, b in marks]
        if len(set(inner)) != 4 or len(set(outside)) < 2 or set(inner) & set(outside):
            raise Invalid("K4 marking has repeated or overlapping vertices")
        if any(v not in graph for v in inner + outside):
            raise Invalid("K4 marking uses an unknown vertex")
        for i, u in enumerate(inner):
            for v in inner[i + 1:]:
                if graph.number_of_edges(u, v) != 1:
                    raise Invalid("marked inner vertices do not induce a simple K4")
        for u, v in marks:
            outside_edges = [(a, b) for a, b in graph.edges(u) if b != u and b not in inner]
            if len(outside_edges) != 1 or outside_edges[0][1] != v:
                raise Invalid("marked inner vertex does not have exactly the recorded dangling edge")
        pairings = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
        for pairing, child_cert in zip(pairings, cert.children):
            child_graph = nx.MultiGraph()
            child_graph.add_nodes_from(v for v in graph if v not in inner)
            for u, v, key in graph.edges(keys=True):
                if u not in inner and v not in inner:
                    child_graph.add_edge(u, v, key=key)
            for a, b in pairing:
                child_graph.add_edge(outside[a], outside[b])
            verify(child_graph, child_cert)
        return
    raise Invalid(f"unsupported node type {cert.kind}")


def check_file(path: Path, has_header: bool) -> int:
    seen = set()
    with path.open(encoding="ascii", newline="") as stream:
        rows = csv.reader(stream, delimiter="\t")
        if has_header and next(rows, None) != ["order", "graph6", "reduction"]:
            raise Invalid(f"unexpected header in {path}")
        for line_number, row in enumerate(rows, 2 if has_header else 1):
            if len(row) != 3:
                raise Invalid(f"{path}:{line_number}: expected three columns")
            try:
                order = int(row[0])
                graph = graph6(row[1])
                if row[1] in seen:
                    raise Invalid("duplicate graph6 record")
                if graph.number_of_nodes() != order:
                    raise Invalid("stated order differs from graph6 order")
                cert = Parser(row[2]).parse()
                verify(graph, cert)
                seen.add(row[1])
            except (Invalid, ValueError, nx.NetworkXException) as error:
                raise Invalid(f"{path}:{line_number}: {error}") from error
    return len(seen)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--section7", type=Path, required=True, help="headered 147-row replay TSV")
    parser.add_argument("--order20", type=Path, required=True, help="headerless 144-row replay TSV")
    args = parser.parse_args()
    total = 0
    for path, header, expected in ((args.section7, True, 147), (args.order20, False, 144)):
        verified = check_file(path, header)
        if verified != expected:
            raise Invalid(f"{path}: verified {verified} rows, expected {expected}")
        print(f"{path}: verified {verified} reduction certificates")
        total += verified
    print(f"verified {total} certificates")


if __name__ == "__main__":
    main()
