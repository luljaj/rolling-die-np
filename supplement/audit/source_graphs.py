"""Compare direct vertex permutations with compiled planar switch choices.

Enumerate loopless cubic multigraph types through eight vertices and all their
spherical rotation systems. Vary the cut vertex through six vertices. Cyclic
orders of a tour identify parallel arcs with the same ordered endpoints.
"""

import sys
import time
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from source_to_labels import source_program


def cubic_graphs(n):
    ij = list(combinations(range(n), 2))
    rem = [3] * n
    vec = [0] * len(ij)
    iv = {p: i for i, p in enumerate(ij)}
    reprmaps = [
        [iv[tuple(sorted((p[i], p[j])))] for i, j in ij] for p in permutations(range(n))
    ]
    known = set()

    def extend(k):
        if k == len(ij):
            if any(rem):
                return
            key = tuple(vec)
            if key in known:
                return
            known.update(tuple(key[i] for i in perm) for perm in reprmaps)
            yield [e for e, x in zip(ij, key) for _ in range(x)]
            return
        i, j = ij[k]
        if k and ij[k - 1][0] != i and rem[ij[k - 1][0]]:
            return
        for count in range(min(rem[i], rem[j]) + 1):
            vec[k] = count
            rem[i] -= count
            rem[j] -= count
            yield from extend(k + 1)
            rem[i] += count
            rem[j] += count

    yield from extend(0)


def planar_orders(n, edges):
    incidences = [[e for e, ends in enumerate(edges) if v in ends] for v in range(n)]
    comp = [*range(n)]
    for x, y in edges:
        a, b = comp[x], comp[y]
        comp = [b if v == a else v for v in comp]
    c = len(set(comp))
    for flips in product((False, True), repeat=n):
        orders = [
            ([e[0], e[2], e[1]] if flip else e) for e, flip in zip(incidences, flips)
        ]
        unseen = {(v, e) for v in range(n) for e in orders[v]}
        faces = 0
        while unseen:
            v, e = next(iter(unseen))
            while (v, e) in unseen:
                unseen.remove((v, e))
                a, b = edges[e]
                v = b if v == a else a
                e = orders[v][(orders[v].index(e) + 1) % 3]
            faces += 1
        if n - len(edges) + faces == 2 * c:
            yield orders


def test_orientations(n, edges):
    cycles = [
        (p, (p[1:] + p[:1])) for tail in permutations(range(1, n)) for p in [(0, *tail)]
    ]
    base = {frozenset(e) for e in edges}
    cycles = [(p, q) for p, q in cycles if all(frozenset(e) in base for e in zip(p, q))]
    for mask in range(1 << len(edges)):
        arcs = [p if mask & (1 << i) else p[::-1] for i, p in enumerate(edges)]
        indeg = [0] * n
        for a, b in arcs:
            indeg[b] += 1
        if any(k not in (1, 2) for k in indeg):
            continue
        d = set(arcs)
        want = sum(all((x, y) in d for x, y in zip(p, q)) for p, q in cycles)
        yield arcs, want


def circuit_count(events, modes):
    it = iter(modes)
    active = []
    other = {}
    serial = 0
    closed = 0

    def birth(i):
        nonlocal serial
        a, b = serial, serial + 1
        serial += 2
        active[i:i] = [a, b]
        other[a] = b
        other[b] = a

    def cap(i):
        nonlocal closed
        a, b = active[i : i + 2]
        del active[i : i + 2]
        p, q = other.pop(a), other.pop(b)
        if p == b:
            closed += 1
        else:
            other[p] = q
            other[q] = p

    for kind, i in events:
        if kind == "birth":
            birth(i)
        elif kind == "death":
            cap(i)
        elif next(it):
            cap(i + 2)
            cap(i)
            birth(i + 1)
            birth(i + 1)
        else:
            cap(i + 3)
            cap(i + 1)
            birth(i)
            birth(i)
    assert not other
    return closed


@lru_cache(maxsize=50000)
def classify(events):
    switches = sum(kind == "switch" for kind, _ in events)
    settings = product((False, True), repeat=switches)
    wins = sum(circuit_count(events, modes) == 1 for modes in settings)
    return wins, 1 << switches


def run():
    start = time.monotonic()
    totalgraphs = totalorders = totaltests = totalswitches = totalyes = 0
    for n in [2, 4, 6, 8]:
        graphs = orders = tests = states = positives = 0
        for edges in cubic_graphs(n):
            rot = list(planar_orders(n, edges))
            if not rot:
                continue
            graphs += 1
            orders += len(rot)
            orientations = list(test_orientations(n, edges))
            for rings in rot:
                for arcs, want in orientations:
                    for cut in range(n) if n < 8 else (0,):
                        renumbered = [((u - cut) % n, (v - cut) % n) for u, v in arcs]
                        events, _ = source_program(
                            renumbered, rings[cut:] + rings[:cut]
                        )
                        win, assignments = classify(tuple(events))
                        if win != want:
                            raise AssertionError(
                                (n, edges, rings, arcs, cut, want, win, events)
                            )
                        states += assignments
                        tests += 1
                        positives += want > 0
        totalgraphs += graphs
        totalorders += orders
        totaltests += tests
        totalswitches += states
        totalyes += positives
        print(
            (
                n,
                graphs,
                orders,
                tests,
                states,
                positives,
                round(time.monotonic() - start, 2),
            ),
            flush=True,
        )
    print(
        "total",
        totalgraphs,
        totalorders,
        totaltests,
        totalswitches,
        totalyes,
        "distinct words",
        classify.cache_info().currsize,
        "seconds",
        time.monotonic() - start,
    )


if __name__ == "__main__":
    run()
