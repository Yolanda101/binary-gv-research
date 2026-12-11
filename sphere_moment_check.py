"""Exact checks for the GV three-point benchmarks; standard library only."""
from itertools import combinations
from math import comb


GENERATORS = tuple(int(value, 16) for value in """
4434b46200159c37 39285b08256d8104 77a2cbd48b885631
9d811d5fa623e7e6 74bce38194cac42a 3f0abbc6190ccf05
e747404368800a07 b86549eea8efa5a6 ce4cbe49a04e1546
91d74a2c1f09583e 3def30cdd0bc79e9
""".split())


def check_fixture():
    code = [0]
    for generator in GENERATORS:
        code += [word ^ generator for word in code]
    assert len(code) == len(set(code)) == 2048
    assert all(0 <= word < 2**64 for word in code)
    nonzero = [word.bit_count() for word in code if word]
    assert (min(nonzero), max(nonzero)) == (19, 48)
    shell = [word for word in code if word.bit_count() == 24]
    assert len(shell) == 33
    rooted = sum((x ^ y).bit_count() == 30 for x in shell for y in shell)
    assert rooted == 278
    assert rooted * len(code) == 569_344
    print("Length 64: 2,048 words; weights 19–48; 569,344 ordered (24,24,30) triples.")


def check_sphere():
    # Count at one ambient center, by ordered pair and by the overlap formula.
    n, r = 12, 4
    sphere = [sum(1 << j for j in support)
              for support in combinations(range(n), r)]
    v = len(sphere)
    assert v == comb(n, r)
    counts = [0] * (n + 1)
    for x in sphere:
        for y in sphere:
            counts[(x ^ y).bit_count()] += 1
    for a in range(r + 1):
        i = 2 * a
        assert counts[i] == v * comb(r, a) * comb(n - r, a)
        assert counts[i] == comb(n, i) * comb(i, a) * comb(n - i, r - a)
    assert sum(counts) == v**2 and not any(counts[1::2])
    assert sum(counts[4:7]) == 194_040
    print("Length 12: exact sphere overlaps match the hypergeometric distance count.")


if __name__ == "__main__":
    check_fixture()
    check_sphere()
