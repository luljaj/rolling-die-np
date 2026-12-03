"""Independent finite verifier using face normals and a row transfer matrix."""

import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from random import Random
from time import perf_counter

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from board_compiler import board

normal = [None, (0, 0, 1), (1, 0, 0), (0, -1, 0), (0, 1, 0), (-1, 0, 0), (0, 0, -1)]


def cross(a, b):
    (x, y, z), (u, v, w) = a, b
    return y * w - z * v, z * u - x * w, x * v - y * u


# d = north,east,south,west. The face arriving at the top after a
# step is the old face on the side opposite to the direction of that step.
pose = {}
for t in range(1, 7):
    pose[t] = []
    for e in range(1, 7):
        s = cross(normal[e], normal[t])
        if s != (0, 0, 0):
            south = normal.index(s)
            pose[t].append((south, 7 - e, 7 - south, e))
assert all(len(v) == 4 for v in pose.values())
assert [p for p in pose[1] if p[2] == 4] == [(3, 5, 4, 2)]


@lru_cache(None)
def cell(top, north, east, south, west):
    labels = (north, east, south, west)
    ok = set()
    for p in pose[top]:
        available = [d for d in range(4) if labels[d] == 7 or labels[d] == p[d]]
        for a, b in combinations(available, 2):
            ok.add((1 << a) | (1 << b))
    return tuple(sorted(ok))


@lru_cache(20000)
def row_choices(cells, above):
    w = len(cells)
    result = []

    def visit(x, west, masks):
        if x == w:
            if not west:
                result.append(tuple(masks))
            return
        n = bool((above >> x) & 1)
        for m in cells[x]:
            if bool(m & 1) == n and bool(m & 8) == west:
                masks.append(m)
                visit(x + 1, bool(m & 2), masks)
                masks.pop()

    visit(0, False, [])
    return tuple(result)


@lru_cache(100000)
def push(old, row):
    w = len(row)
    parent = {}

    def root(a):
        p = parent.setdefault(a, a)
        while p != a:
            a, p = p, parent[p]
        return a

    def link(a, b):
        a, b = root(a), root(b)
        if a != b:
            parent[a] = b

    for x, y in old:
        link(x, y)
    for x, m in enumerate(row):
        v = 2 * w + x
        root(v)
        if m & 1:
            link(v, x)
        if m & 2:
            link(v, v + 1)
        if m & 4:
            link(v, 3 * w + x)
    leaves = {root(k): [] for k in parent}
    for k in parent:
        if w <= k < 2 * w:
            leaves[root(k)].append(k)
        elif k >= 3 * w:
            leaves[root(k)].append(k - 3 * w)
    assert all(len(v) in (0, 2) for v in leaves.values())
    cycles = sum(not v for v in leaves.values())
    return tuple(sorted(tuple(sorted(v)) for v in leaves.values() if v)), cycles


@lru_cache(None)
def northmask(pairs, w):
    return sum(1 << v for pair in pairs for v in pair if v < w)


def row_domains(rows, upper, lower, down_mask, start, stop):
    """Yield the legal direction pairs in one row with one row of lookahead."""
    if start >= stop:
        return
    w = len(rows[0])

    @lru_cache(2048)
    def domain(before, line, after):
        return tuple(
            cell(
                line[i],
                before[i],
                line[i + 1] if i + 1 < w else 0,
                after[i],
                line[i - 1] if i else 0,
            )
            for i in range(w)
        )

    previous = None
    before, line = tuple(upper), tuple(rows[start])
    for y in range(start, stop):
        after = tuple(lower if y + 1 == stop else rows[y + 1])
        current = domain(before, line, after)
        if previous is not None:
            yield filter_below(previous, current)
        previous = current
        before, line = line, after
    yield tuple(
        tuple(m for m in opts if bool(m & 4) == bool((down_mask >> x) & 1))
        for x, opts in enumerate(previous)
    )


def transfer(rows, upper, lower, up_mask, down_mask, start=0, stop=None):
    """Count covers by boundary pairing and number of detached cycles."""
    if stop is None:
        stop = len(rows)
    w = len(rows[0])
    old = tuple((i, w + i) for i in range(w) if (up_mask >> i) & 1)
    counts = Counter({(old, 0): 1})
    for cells in row_domains(rows, upper, lower, down_mask, start, stop):
        new = Counter()
        for (pairs, loops), ways in counts.items():
            for choice in row_choices(cells, northmask(pairs, w)):
                fresh, extra = push(pairs, choice)
                new[(fresh, loops + extra)] += ways
        counts = new
        if not counts:
            break
    return {
        key: val for key, val in counts.items() if northmask(key[0], w) == down_mask
    }


@lru_cache(20000)
def filter_below(current, under):
    return tuple(
        tuple(m for m in here if any(bool(m & 4) == bool(u & 1) for u in there))
        for here, there in zip(current, under)
    )


def pairkey(pairs):
    return tuple(sorted(tuple(sorted(p)) for p in pairs))


def test_bands():
    kframe = krigid = kselector = 0
    for w in range(6, 23, 2):
        full = (1 << w) - 1
        rows = board(w, [])
        top = [7, 7] + [0] * (w - 2)
        want = pairkey([(w, 0), (w + 1, 1)] + [(i, i + 1) for i in range(2, w, 2)])
        f = transfer(rows, top, rows[11], 3, full, 0, 11)
        assert f == {(want, 0): 1}, (w, f)
        flip = lambda lab: 7 - lab if lab in (2, 5) else lab
        flipped = [list(map(flip, row)) for row in rows]
        assert transfer(flipped, top, flipped[11], 3, full, 0, 11) == {}
        kframe += 1
        for i in range(w - 1):
            rows = board(w, [("rigid", i)])
            # Keep the entire width, including all uninvolved columns and both physical walls.
            a, b = 10, 27
            actual = transfer(rows, rows[a - 1], rows[b], full, full, a, b)
            want = pairkey(
                [(w + i, w + i + 1), (i, i + 1)]
                + [(w + j, j) for j in range(w) if j not in (i, i + 1)]
            )
            assert actual == {(want, 0): 1}, (w, i, actual)
            krigid += 1
        for i in range(w - 4):
            rows = board(w, [("switch", i)])
            a, b = 10, 31
            actual = transfer(rows, rows[a - 1], rows[b], full, full, a, b)
            spectrum = Counter()
            for (pairs, loops), ways in actual.items():
                spectrum[loops] += ways
            assert spectrum == {0: 2, 2: 6, 4: 6, 6: 2}, (w, i, spectrum)
            side = [(w + j, j) for j in range(w) if not i <= j < i + 5]
            expected = set()
            lanes = range(i, i + 5)
            for j in (lanes, lanes[::-1]):
                expected.add(
                    pairkey(
                        side
                        + [
                            (w + j[0], j[4]),
                            (w + j[1], w + j[2]),
                            (w + j[3], w + j[4]),
                            (j[0], j[1]),
                            (j[2], j[3]),
                        ]
                    )
                )
            assert {
                (pairs, ways) for (pairs, loops), ways in actual.items() if not loops
            } == {(p, 1) for p in expected}
            kselector += 1
    print("PHYSICAL BANDS", kframe, krigid, kselector, flush=True)


def closed_counts(rows, cycle=False):
    w = len(rows[0])
    if cycle:
        f = transfer(rows, [0] * w, [0] * w, 0, 0)
        return sum(f.values()), f.get(((), 1), 0)
    start = [7, 7] + [0] * (w - 2)
    f = transfer(rows, start, [0] * w, 3, 0)
    return sum(f.values()), f.get((((w, w + 1),), 0), 0)


def spanning_counts(rows):
    """Count all covers and spanning paths with endpoints at the first two cells."""
    w = len(rows[0])
    upper = [7, 7] + [0] * (w - 2)
    lower = [0] * w

    @lru_cache(20000)
    def cover_options(cells, above):
        # A count of degree-valid covers only needs the occupied frontier edges.
        options = Counter()
        for row in row_choices(cells, above):
            below = sum(1 << i for i, directions in enumerate(row) if directions & 4)
            options[below] += 1
        return tuple(options.items())

    @lru_cache(60000)
    def path_options(cells, pairs):
        # A component already closed behind the frontier can never join the path.
        options = Counter()
        for row in row_choices(cells, northmask(pairs, w)):
            fresh, closed = push(pairs, row)
            if closed == 0:
                options[fresh] += 1
        return tuple(options.items())

    def advance(counts, cells, options):
        fresh = Counter()
        for state, ways in counts.items():
            for destination, multiplicity in options(cells, state):
                fresh[destination] += ways * multiplicity
        return fresh

    covers = Counter({3: 1})
    paths = Counter({((0, w), (1, w + 1)): 1})
    for cells in row_domains(rows, upper, lower, 0, 0, len(rows)):
        covers = advance(covers, cells, cover_options)
        paths = advance(paths, cells, path_options)
    final_pair = ((w, w + 1),)
    assert set(covers) <= {0} and set(paths) <= {final_pair}
    return covers[0], paths[final_pair]


def brute(rows):
    # Literal self-avoiding walks in full orientation, from either the given
    # top-left endpoint or any label-compatible posture at that endpoint.
    w, h = len(rows[0]), len(rows)
    D = ((-1, 0), (0, 1), (1, 0), (0, -1))
    ans = 0

    def dfs(y, x, t, e, s, used):
        nonlocal ans
        if (y, x) == (0, 1):
            ans += len(used) == w * h
            return
        steps = ((s, e, 7 - t), (7 - e, t, s), (7 - s, e, t), (e, 7 - t, s))
        for (dy, dx), (nt, ne, ns) in zip(D, steps):
            q = (y + dy, x + dx)
            if (
                0 <= q[0] < h
                and 0 <= q[1] < w
                and q not in used
                and rows[q[0]][q[1]] == nt
            ):
                used.add(q)
                dfs(*q, nt, ne, ns, used)
                used.remove(q)

    t = rows[0][0]
    for p in pose[t]:
        dfs(0, 0, t, p[3], p[0], {(0, 0)})
    return ans


def calibration():
    # All 6^4 2x2 arrays; enumeration includes 24 poses and unlimited degree
    # for other corners subject only to the literal walk through the rectangle.
    from itertools import product

    n = 0
    for data in product(range(1, 7), repeat=4):
        rows = (data[:2], data[2:])
        counts = closed_counts(rows)
        assert brute(rows) == counts[1] and counts == spanning_counts(rows), rows
        n += 1
    rng = Random(470)
    for h, w in [(2, 3), (3, 4), (4, 4)]:
        for _ in range(300):
            rows = [[rng.randrange(1, 7) for _ in range(w)] for _ in range(h)]
            counts = closed_counts(rows)
            assert brute(rows) == counts[1] and counts == spanning_counts(rows), rows
            n += 1
    print("CALIBRATION", n, flush=True)


def prisms():
    from ribbon_sweep import runs

    for answer, rows in runs():
        result = closed_counts(rows)
        print("PRISM", len(rows[0]), len(rows), result, flush=True)
        assert result == (256, int(answer))
        # The cycle board has background in the entire top frame.
        base = [(1, 5, 6, 2), (4,) * 4, (6, 2, 1, 5), (3,) * 4]
        top = [[base[y % 4][x % 4] for x in range(len(rows[0]))] for y in range(10)]
        c = closed_counts(top + rows[10:], cycle=True)
        print("CYCLE", len(rows[0]), len(rows), c, flush=True)
        assert c == result


if __name__ == "__main__":
    for f in (calibration, test_bands, prisms):
        start = perf_counter()
        f()
        print(f.__name__, round(perf_counter() - start, 2), "seconds", flush=True)
