"""Trace each original switch diagram and independently compose its fixed-width wiring."""

import random
import sys
import time
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from board_compiler import fixed_width
from ribbon_sweep import sweep

rng = random.Random(20261202)
phys = (
    ((0, 5), (1, 2), (3, 4), (6, 7), (8, 9)),
    ((4, 9), (0, 1), (2, 3), (5, 6), (7, 8)),
)


def choices(v):
    shift = rng.randrange(10)
    orientation = rng.choice([-1, 1])
    permutation = [(shift + orientation * t) % 10 for t in range(10)]
    variants = [
        (v, [(permutation[a], permutation[b]) for a, b in match]) for match in phys
    ]
    rng.shuffle(variants)
    return variants


def pair_dict(pairs):
    return {k: v for a, b in pairs for k, v in ((a, b), (b, a))}


def check_sector_numbering():
    """Recover the black regions by walking each boundary arc and its next chord."""
    for matching, physical_triple, logical_triple in zip(
        phys, ({0, 2, 4}, {4, 6, 8}), ({0, 2, 4}, {0, 6, 8}), strict=True
    ):
        mate = pair_dict(matching)
        unseen = set(range(0, 10, 2))
        regions = []
        while unseen:
            start = min(unseen)
            sector = start
            region = set()
            while sector in unseen:
                region.add(sector)
                unseen.remove(sector)
                sector = mate[(sector + 1) % 10]
            assert sector == start
            regions.append(region)
        assert sorted(map(len, regions)) == [1, 1, 3]
        assert physical_triple in regions
        # Reflecting terminal p to 5-p sends the gap after p to the gap after 4-p.
        assert {(4 - p) % 10 for p in physical_triple} == logical_triple
        shifted = pair_dict([((a + 5) % 10, (b + 5) % 10) for a, b in matching])
        assert shifted == mate


@cache
def planar_pairs(n):
    if not n:
        return [()]
    return [
        ((0, j),)
        + tuple((a + 1, b + 1) for a, b in p)
        + tuple((a + j + 1, b + j + 1) for a, b in q)
        for j in range(1, n, 2)
        for p in planar_pairs(j - 1)
        for q in planar_pairs(n - j - 1)
    ]


def planar_random(word):
    if not word:
        return []
    j = rng.randrange(1, len(word), 2)
    return (
        [(word[0], word[j])] + planar_random(word[1:j]) + planar_random(word[j + 1 :])
    )


def two(match):
    a, b = rng.randrange(10), rng.randrange(10)
    boundary = [(0, (a + k) % 10) for k in range(1, 10)] + [
        (1, (b + k) % 10) for k in range(1, 10)
    ]
    return [((0, a), (1, b))] + [(boundary[i], boundary[j]) for i, j in match]


def generated(n):
    boundary = [(0, k) for k in range(10)]
    ext = []
    for v in range(1, n):
        i = rng.randrange(len(boundary))
        j = rng.randrange(10)
        ext.append((boundary[i], (v, j)))
        boundary[i : i + 1] = [(v, (j + k) % 10) for k in range(1, 10)]
    return ext + planar_random(boundary)


def source_loops(outside, local, selected):
    # Trace alternating exterior and interior involutions on the original ports.
    inn = pair_dict(
        [((v, a), (v, b)) for v, w in local.items() for a, b in w[selected[v]][1]]
    )
    pending = set(outside)
    result = 0
    while pending:
        p = next(iter(pending))
        result += 1
        while p in pending:
            pending.remove(p)
            p = inn[p]
            pending.remove(p)
            p = outside[p]
    return result


def board_loops(w, ops, bits):
    # Store each remaining lane's former partner. Stitch every actual ordinary cap
    # and five-wide physical operation, then close against consecutive lower pairs.
    mate = [x ^ 1 for x in range(w)]
    count = 0

    def cap(a, b):
        x, y = mate[a], mate[b]
        if x == b:
            assert y == a
            return 1
        assert a != x and b != y
        mate[x] = y
        mate[y] = x
        return 0

    bits = iter(bits)
    for name, i in ops:
        if name == "rigid":
            count += cap(i, i + 1)
            mate[i] = i + 1
            mate[i + 1] = i
        else:
            a, b, c, d, e = range(i, i + 5)
            if next(bits):
                a, b, d, e = e, d, b, a
            count += cap(b, c)
            count += cap(d, e)
            x = mate[a]
            mate[x] = e
            mate[e] = x
            mate[a] = b
            mate[b] = a
            mate[c] = d
            mate[d] = c
    for i in range(0, w, 2):
        count += cap(i, i + 1)
    return count


def check(n, exterior):
    outside = pair_dict(exterior)
    names = list(range(n))
    rng.shuffle(names)
    local = {v: choices(v) for v in names}
    events, gates = sweep(outside, local)
    w, ops = fixed_width(events)
    assert len(gates) == n
    # At most 24 events per isolated switch, n-1 attachments and 4n+1 final caps.
    assert len(events) <= 29 * n
    assert w <= 8 * n + 22
    # A single event costs at most w-1 generators; the last cap uses the bottom.
    assert len(ops) <= (len(events) - 1) * (w - 1) + w // 2 - 1
    for bs in product(range(2), repeat=n):
        localbits = {v: which[b] for (v, which), b in zip(gates, bs)}
        source = source_loops(outside, local, localbits)
        compiled = board_loops(w, ops, bs)
        assert compiled == source, (outside, local, gates, bs, source, compiled)
        sizes[n][source] += 1
    global peakops, peakwidth
    peakops = max(peakops, len(ops))
    peakwidth = max(peakwidth, w)


def report(label, start):
    print(
        label,
        "diagrams",
        diagrams,
        "assignments",
        sum(sum(x.values()) for x in sizes.values()),
        "max_ops",
        peakops,
        "max_w",
        peakwidth,
        "elapsed",
        round(time.monotonic() - start, 1),
        flush=True,
    )


sizes = {i: Counter() for i in range(1, 8)}
peakops = peakwidth = diagrams = 0
if __name__ == "__main__":
    check_sector_numbering()
    start = time.monotonic()
    for match in planar_pairs(10):
        check(1, [((0, i), (0, j)) for i, j in match])
        diagrams += 1
    for match in planar_pairs(18):
        check(2, two(match))
        diagrams += 1
    report("exhaustive Catalan families", start)
    for n in range(3, 8):
        for i in range(20 if n < 7 else 10):
            check(n, generated(n))
            diagrams += 1
    report("all", start)
    print("by_switches", [(n, sum(row.values())) for n, row in sizes.items()])
    print(
        "one_to_max_component_count",
        min(k for row in sizes.values() for k in row),
        max(k for row in sizes.values() for k in row),
    )
