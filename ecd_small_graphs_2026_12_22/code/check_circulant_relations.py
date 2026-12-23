#!/usr/bin/env python3
"""Finite check for Lemma lem:finding-relation in the paper.

For every odd n with 7 <= n <= 55 and all steps 0 < a < b < n/2 with a+b and a-b
invertible modulo n, look for odd 0 < p <= q with 4p+2q-2 <= n and q*a = +-p*b
or q*b = +-p*a modulo n. Every pair without one must be isomorphic, by an
invertible scaling, to one of the listed exceptions.
"""
from math import gcd


def has_relation(n, a, b):
    return any((q * s + e * p * t) % n == 0
               for q in range(1, n, 2)
               for p in range(1, q + 1, 2) if 4 * p + 2 * q - 2 <= n
               for s, t in ((a, b), (b, a)) for e in (1, -1))


def scalings(n, a, b):
    return {frozenset(min(k * s % n, -k * s % n) for s in (a, b))
            for k in range(1, n) if gcd(k, n) == 1}


checked = 0
found = set()
for n in range(7, 56, 2):
    for a in range(1, (n + 1) // 2):
        for b in range(a + 1, (n + 1) // 2):
            if gcd(a + b, n) != 1 or gcd(b - a, n) != 1:
                continue
            checked += 1
            if has_relation(n, a, b):
                continue
            orbit = scalings(n, a, b)
            if frozenset((1, 2)) in orbit:
                found.add("C_n(1,2)")
                continue
            hit = [e for e in ((15, 3, 5), (17, 3, 5), (21, 3, 7))
                   if e[0] == n and frozenset(e[1:]) in orbit]
            assert hit, (n, a, b)
            found.add("C_%d(%d,%d)" % hit[0])
print("pairs checked:", checked)
print("without a relation, up to isomorphism:", sorted(found))


# The table for small orders in the appendix: (i, j, n, (x, y)).
TABLE = [
    (2, 3, 9, (-1, 3)),
    (2, 3, 11, (-3, 1)),
    (2, 3, 13, (-5, -1)),
    (2, 3, 17, (-5, 1)),
    (2, 3, 19, (-7, -1)),
    (2, 3, 21, (-5, 3)),
    (2, 3, 23, (-7, 1)),
    (2, 3, 27, (-7, 3)),
    (2, 3, 29, (-9, 1)),
    (2, 3, 31, (-11, -1)),
    (2, 3, 33, (-9, 3)),
    (2, 3, 37, (-13, -1)),
    (2, 3, 39, (-11, 3)),
    (2, 3, 41, (-13, 1)),
    (1, 4, 17, None),
    (1, 4, 19, (-5, -1)),
    (1, 4, 23, (-5, 3)),
    (1, 4, 29, (-7, 1)),
    (1, 4, 31, (-7, 3)),
    (3, 4, 17, (-5, -1)),
    (3, 4, 19, (-1, 5)),
    (3, 4, 23, (-5, 1)),
    (3, 4, 25, (-7, -1)),
    (3, 4, 27, (-3, 5)),
    (3, 4, 29, (-5, 3)),
    (3, 4, 31, (-7, 1)),
    (3, 4, 33, (-9, -1)),
    (3, 4, 37, (-7, 3)),
    (3, 4, 39, (-9, 1)),
    (2, 5, 25, (-3, 5)),
    (2, 5, 29, (-7, -3)),
    (2, 5, 31, (-5, 3)),
    (4, 5, 25, (-1, 5)),
    (4, 5, 29, (-5, 1)),
    (4, 5, 31, (-7, -1)),
    (4, 5, 35, (-3, 5)),
    (4, 5, 37, (-5, 3)),
    (4, 5, 41, (-9, -1)),
    (4, 5, 43, (-11, -3)),
    (5, 6, 37, (-7, -1)),
    (5, 6, 39, (-9, -3)),
    (5, 6, 41, (-11, -5)),
    (5, 6, 43, (-3, 5)),
    (5, 6, 45, (-5, 3)),
    (5, 6, 47, (-7, 1)),
    (6, 7, 49, (-1, 7)),
    (6, 7, 51, (-3, 5)),
    (6, 7, 53, (-5, 3)),
    (3, 6, 39, (-9, -5)),
    (3, 6, 39, (-5, 3)),
    (3, 6, 39, (-7, -1)),
]
for i, j, n, e in TABLE:
    if e is None:
        assert (i, j, n) == (1, 4, 17)
        continue
    x, y = e
    assert x % 2 and y % 2 and i * y - j * x == n
    assert 4 * min(abs(x), abs(y)) + 2 * max(abs(x), abs(y)) - 2 <= n
listed = {(i, j, n) for i, j, n, _ in TABLE}
needed = set()
for j in range(3, 28):
    for i in range(1, j):
        g = gcd(i, j)
        for n in range(j * j | 1, 56, 2):
            if ((i + j) % 2 and n % g == 0 and n * (j - 2) < j * (4 * j + 2 * i - 2)
                    and g % gcd(j - i, n) == 0 and g % gcd(j + i, n) == 0):
                needed.add((i, j, n))
assert needed == listed, (needed - listed, listed - needed)
print("table for small orders:", len(listed), "cases, complete")
