"""Prove the rigid wiring and end-frame signatures using Boolean unit clauses.

The variables are internal edges. An exterior port consumes one degree at
its cell but imposes no die orientation in the formula. The only inputs
imported from the construction are its two printed digit templates.
"""

import sys
from pathlib import Path

from sat_boards import STATES, local_clauses, roll

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from rigid_tiles import CAP_CUP, END_FRAME

DIRECTIONS = ((-1, 0), (0, 1), (1, 0), (0, -1))


def background(y, x):
    pose = (1, 2, 3)
    for _ in range(x % 4):
        pose = roll(pose, 1)
    for _ in range(y % 4):
        pose = roll(pose, 2)
    return pose


def propagate(clauses):
    known = set()
    rounds = []
    while True:
        forced = set()
        for clause in clauses:
            if any(literal in known for literal in clause):
                continue
            remaining = [literal for literal in clause if -literal not in known]
            assert remaining, "An empty clause disproves the existence of a cover"
            if len(remaining) == 1:
                forced.add(remaining[0])
        if not forced:
            return known, rounds
        assert not any(-v in forced for v in forced)
        known.update(forced)
        rounds.append(len(forced))


def check(template, left=0, right=0, frame=False):
    rows = [
        [
            int(line[x]) if 0 <= x < len(line) else background(y, x)[0]
            for x in range(-left, len(line) + right)
        ]
        for y, line in enumerate(template)
    ]
    h, w = len(rows), len(rows[0])
    ports = {(h - 1, x) for x in range(w)}
    ports.update((0, x) for x in range(2 if frame else w))
    numbers = {}
    clauses = set()
    for y, row in enumerate(rows):
        for x, top in enumerate(row):
            labels = []
            local_ids = {}
            for d, (dy, dx) in enumerate(DIRECTIONS):
                ny, nx = y + dy, x + dx
                label = rows[ny][nx] if 0 <= ny < h and 0 <= nx < w else 0
                labels.append(label)
                if label and label not in (top, 7 - top):
                    edge = tuple(sorted(((y, x), (ny, nx))))
                    local_ids[d + 1] = numbers.setdefault(edge, len(numbers) + 1)
            degree = 1 if (y, x) in ports else 2
            for clause in local_clauses(top, tuple(labels), degree):
                clauses.add(
                    tuple(
                        sorted(
                            local_ids[v] if v > 0 else -local_ids[-v] for v in clause
                        )
                    )
                )

    known, rounds = propagate(clauses)
    assert {abs(v) for v in known} == set(numbers.values())
    assert all(any(v in known for v in clause) for clause in clauses)
    neighbors = {(y, x): [] for y in range(h) for x in range(w)}
    for (a, b), v in numbers.items():
        if v in known:
            neighbors[a].append(b)
            neighbors[b].append(a)

    poses = {}
    for (y, x), adjacent in neighbors.items():
        assert len(adjacent) == (1 if (y, x) in ports else 2)
        options = [
            state
            for state in STATES
            if state[0] == rows[y][x]
            and all(
                roll(state, DIRECTIONS.index((ny - y, nx - x)))[0] == rows[ny][nx]
                for ny, nx in adjacent
            )
        ]
        (pose,) = options
        poses[y, x] = pose
        if (y, x) in ports and (not frame or y == h - 1):
            assert pose == background(y, x - left)
    if frame:
        assert poses[0, 0] == (1, 2, 3)
    for (y, x), adjacent in neighbors.items():
        for ny, nx in adjacent:
            assert (
                roll(poses[y, x], DIRECTIONS.index((ny - y, nx - x))) == poses[ny, nx]
            )

    seen = set()
    pairings = set()
    for start in sorted(ports):
        if start in seen:
            continue
        at, previous = start, None
        while True:
            assert at not in seen
            seen.add(at)
            onward = [q for q in neighbors[at] if q != previous]
            if not onward:
                break
            previous, at = at, onward[0]
        pairings.add(frozenset((start, at)))
    assert len(seen) == w * h
    if frame:
        expected = [((0, x), (h - 1, x)) for x in (0, 1)]
        expected.extend(((h - 1, x), (h - 1, x + 1)) for x in range(2, w, 2))
    else:
        expected = [((y, left), (y, left + 1)) for y in (0, h - 1)]
        expected.extend(
            ((0, x), (h - 1, x)) for x in range(w) if x not in (left, left + 1)
        )
    assert pairings == {frozenset(pair) for pair in expected}
    print(
        "frame" if frame else f"rigid guards {left},{right}",
        f"{len(numbers)} variables, {len(clauses)} clauses, forced per round {rounds}",
    )


if __name__ == "__main__":
    for left, right in ((0, 0), (0, 1), (1, 0), (1, 1)):
        check(CAP_CUP, left, right)
    check(END_FRAME, frame=True)
