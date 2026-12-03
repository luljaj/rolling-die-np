"""Check the complete source-to-label compiler with an independent SAT encoding.

Run this file with Python and python-sat installed. Only fixture generation imports
the construction. The checker receives digits and uses no gadget or switch data.
"""

import sys
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path


def roll(state, direction):
    top, east, south = state
    return (
        (south, east, 7 - top),
        (7 - east, top, south),
        (7 - south, east, top),
        (east, 7 - top, south),
    )[direction]


def cube_states():
    states = [(1, 2, 3)]
    for state in states:
        for d in range(4):
            after = roll(state, d)
            if after not in states:
                states.append(after)
    assert len(states) == 24
    return states


STATES = cube_states()


@cache
def local_clauses(top, adjacent, degree):
    """CNF on the physical directions 1=N, 2=E, 3=S, 4=W."""
    dirs = [d for d, v in enumerate(adjacent) if v and v not in (top, 7 - top)]
    if len(dirs) < degree:
        return ((),)
    # At least degree: every subset omitting degree-1 edges contains a used edge.
    clauses = [
        tuple(d + 1 for d in group)
        for group in combinations(dirs, len(dirs) - degree + 1)
    ]
    clauses.extend(
        tuple(-d - 1 for d in group) for group in combinations(dirs, degree + 1)
    )
    if degree == 2:
        poses = [s for s in STATES if s[0] == top]
        for a, b in combinations(dirs, 2):
            if not any(
                roll(s, a)[0] == adjacent[a] and roll(s, b)[0] == adjacent[b]
                for s in poses
            ):
                clauses.append((-a - 1, -b - 1))
    return tuple(clauses)


def count_paths(rows):
    """Count paths on a frame board. A single edge fixes the entire die pose."""
    from pysat.solvers import Minisat22

    width, height = len(rows[0]), len(rows)
    n = width * height
    labels = b"".join(bytes(row) for row in rows)
    delta = (-width, 1, width, -1)
    possible = bytearray(n)
    mandatory_ends = []
    paths = models = 0

    # Each allowed undirected edge has one SAT variable at both endpoints.
    # Horizontal variables start at 1, vertical ones at n+1.
    def variable(p, d):
        return (n + 1 + p - width, 1 + p, n + 1 + p, p)[d]

    def walk(start, is_cycle, chosen, seen):
        p, incoming = start, 0
        edges = []
        state = (1, 2, 3) if not is_cycle else None
        while not seen[p]:
            seen[p] = 1
            if state is not None:
                assert state[0] == labels[p]
            options = chosen[p] & ~incoming
            if not options:
                assert not is_cycle and p == 1
                break
            bit = options & -options
            d = bit.bit_length() - 1
            edges.append(variable(p, d))
            p += delta[d]
            incoming = 1 << (d ^ 2)
            if state is not None:
                state = roll(state, d)
        if is_cycle:
            assert p == start
        return edges

    with Minisat22() as sat:
        for p, top in enumerate(labels):
            y, x = divmod(p, width)
            adjacent = (
                labels[p - width] if y else 0,
                labels[p + 1] if x + 1 < width else 0,
                labels[p + width] if y + 1 < height else 0,
                labels[p - 1] if x else 0,
            )
            dirs = [d for d, v in enumerate(adjacent) if v and v not in (top, 7 - top)]
            possible[p] = sum(1 << d for d in dirs)
            if len(dirs) == 1:
                mandatory_ends.append(p)
            for clause in local_clauses(top, adjacent, 1 if p in (0, 1) else 2):
                sat.add_clause(
                    [
                        variable(p, k - 1) if k > 0 else -variable(p, -k - 1)
                        for k in clause
                    ]
                )
        assert mandatory_ends == [0, 1]

        while sat.solve():
            models += 1
            model = [False] + [k > 0 for k in sat.get_model()]
            chosen = bytearray(n)
            for p in range(n):
                for d in (1, 2):
                    if possible[p] & (1 << d) and model[variable(p, d)]:
                        chosen[p] |= 1 << d
                        chosen[p + delta[d]] |= 1 << (d ^ 2)
            seen = bytearray(n)

            path = walk(0, False, chosen, seen)
            if len(path) == n - 1:
                paths += 1
                # Every complete path has n-1 edges, so this excludes only it.
                sat.add_clause([-e for e in path])
            else:
                # No connected spanning path can contain every edge of a cycle.
                for p in range(n):
                    if not seen[p]:
                        sat.add_clause([-e for e in walk(p, True, chosen, seen)])
    return paths, models


def fixtures():
    # Edge IDs in clockwise cyclic order. Sources include a cube, the planar
    # K4, a ladder, and disconnected or antiparallel cases.
    cube = [
        (0, 1),
        (1, 2),
        (2, 3),
        (3, 0),
        (4, 5),
        (5, 6),
        (6, 7),
        (7, 4),
        (0, 4),
        (1, 5),
        (2, 6),
        (3, 7),
    ]
    cube_ring = [
        [0, 8, 3],
        [9, 0, 1],
        [10, 1, 2],
        [2, 3, 11],
        [8, 4, 7],
        [4, 9, 5],
        [5, 10, 6],
        [6, 11, 7],
    ]
    tetra = [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)]
    tetra_ring = [[0, 3, 2], [1, 4, 0], [2, 5, 1], [3, 4, 5]]
    ladder = [(0, 1), (1, 2), (3, 4), (4, 5), (0, 3), (1, 4), (2, 5)]
    ladder_ring = [[0, 4], [1, 5, 0], [6, 1], [4, 2], [2, 5, 3], [3, 6]]
    for family, edges, rings, masks in (
        ("cube", cube, cube_ring, [0, 270, 1295]),
        ("K4", tetra, tetra_ring, [8, 12]),
        ("ladder", ladder, ladder_ring, [67]),
    ):
        for mask in masks:
            arcs = [e if mask & (1 << i) else e[::-1] for i, e in enumerate(edges)]
            yield f"{family}/{mask}", arcs, rings
    # A spanning cycle would have to use 3->0->4->1->3 and still visit 2.
    yield (
        "subdivided K4",
        [(0, 4), (2, 1), (0, 2), (3, 0), (1, 3), (2, 3), (4, 1)],
        [[0, 3, 2], [1, 4, 6], [2, 5, 1], [3, 4, 5], [0, 6]],
    )
    yield (
        "two directed triangles",
        [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)],
        [[0, 2], [1, 0], [2, 1], [3, 5], [4, 3], [5, 4]],
    )
    yield "antiparallel", [(0, 1), (1, 0), (0, 1)], [[0, 1, 2], [2, 1, 0]]


def run():
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from row_transfer import closed_counts
    from source_to_labels import compile_board

    for name, arcs, rings in fixtures():
        allowed = set(arcs)
        expected = sum(
            all((a, b) in allowed for a, b in zip((0,) + p, p + (0,)))
            for p in permutations(range(1, len(rings)))
        )
        rows = compile_board(arcs, rings)
        paths, models = count_paths(rows)
        covers, transfer_paths = closed_counts(rows)
        digest = sha256(b"".join(bytes(row) for row in rows)).hexdigest()
        print(
            name,
            f"{len(rows[0])}x{len(rows)}",
            f"source={expected}",
            f"board={paths}",
            f"row-transfer paths={transfer_paths} of {covers} covers",
            f"SAT models examined={models}",
            digest,
            flush=True,
        )
        assert paths == expected == transfer_paths


def check_joined_cubes(use_transfer=False):
    """Splice two two-solution sources at mandatory arcs, then count paths from digits."""
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from source_to_labels import compile_board

    _, base, rotations = next(item for item in fixtures() if item[0] == "cube/1295")
    size, edge_count = len(rotations), len(base)
    cut = 5
    tail, head = base[cut]
    cycles = []
    for perm in permutations(range(1, size)):
        tour = list(zip((0,) + perm, perm + (0,)))
        if all(arc in base for arc in tour):
            cycles.append(tour)
    assert len(cycles) == 2 and all(base[cut] in tour for tour in cycles)

    # The two replacements are the only inter-copy arcs. Every spanning cycle
    # crosses both, thereby choosing exactly one of the two tours in each cube.
    arcs = base + [(u + size, v + size) for u, v in base]
    arcs[cut], arcs[cut + edge_count] = (tail, head + size), (tail + size, head)
    rings = [r[:] for r in rotations] + [[e + edge_count for e in r] for r in rotations]
    rings[head][rings[head].index(cut)] = cut + edge_count
    rings[head + size][rings[head + size].index(cut + edge_count)] = cut
    rows = compile_board(arcs, rings)
    print(f"Two joined cubes: {len(rows[0])}x{len(rows)}", flush=True)
    if use_transfer:
        from row_transfer import spanning_counts

        covers, paths = spanning_counts(rows)
        print(
            f"Source cycles={len(cycles) ** 2}, spanning paths={paths}, covers={covers}"
        )
        assert covers == 16**8
    else:
        paths, models = count_paths(rows)
        print(
            f"Source cycles={len(cycles) ** 2}, spanning paths={paths}, SAT models={models}"
        )
    print(sha256(b"".join(bytes(row) for row in rows)).hexdigest())
    assert paths == len(cycles) ** 2


if __name__ == "__main__":
    if sys.argv[1:] == ["--joined-cubes"]:
        check_joined_cubes()
    elif sys.argv[1:] == ["--joined-cubes-transfer"]:
        check_joined_cubes(use_transfer=True)
    else:
        run()
