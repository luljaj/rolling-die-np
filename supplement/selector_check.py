"""Exact roll and matching check for the four-row selector in selector.md."""

from collections import defaultdict
from functools import cache


def roll(state, direction):
    top, east, south = state
    return {
        "E": (7 - east, top, south),
        "W": (east, 7 - top, south),
        "S": (7 - south, east, top),
        "N": (south, east, 7 - top),
    }[direction]


def orientations(start):
    result = {start}
    stack = [start]
    while stack:
        for direction in "NSEW":
            neighbor = roll(stack[-1], direction)
            if neighbor not in result:
                result.add(neighbor)
                stack.append(neighbor)
                break
        else:
            stack.pop()
    assert len(result) == 24
    return result


def selector(k, start):
    width = 4 * k + 1
    core = []
    for first in (start, roll(start, "S")):
        states = [first]
        for _ in range(width - 1):
            states.append(roll(states[-1], "E"))
        core.append(states)
    rows = [[roll(s, "N")[0] for s in core[0]],
            [s[0] for s in core[0]], [s[0] for s in core[1]],
            [roll(s, "S")[0] for s in core[1]]]
    assert len(set(rows[0])) == len(set(rows[3])) == 1
    states = orientations(start)
    for r, direction, collar in ((0, "N", 0), (1, "S", 3)):
        for x, expected in enumerate(core[r]):
            compatible = {s for s in states if s[0] == rows[r + 1][x]
                          and roll(s, direction)[0] == rows[collar][x]}
            assert compatible == {expected}
    adjacency = defaultdict(set)
    rungs = []
    for row in range(2):
        for x, state in enumerate(core[row]):
            for dr, dx, direction in ((0, 1, "E"), (1, 0, "S")):
                nr, nx = row + dr, x + dx
                if nr >= 2 or nx >= width or roll(state, direction) != core[nr][nx]:
                    continue
                i, j = 2 * x + row, 2 * nx + nr
                adjacency[i].add(j)
                adjacency[j].add(i)
                if dr:
                    rungs.append(x)
    assert rungs == list(range(0, width, 4))
    assert sum(map(len, adjacency.values())) // 2 == 2 * (width - 1) + k + 1

    @cache
    def matchings(mask):
        if not mask:
            return 1
        i = (mask & -mask).bit_length() - 1
        return sum(matchings(mask ^ (1 << i) ^ (1 << j))
                   for j in adjacency[i] if mask & (1 << j))

    count = matchings((1 << (2 * width)) - 1)
    assert count == k + 1
    return rows, count


if __name__ == "__main__":
    for initial in ((1, 2, 3), (1, 5, 3)):
        for state in sorted(orientations(initial)):
            for k in range(1, 17):
                selector(k, state)
    rows, count = selector(1, (1, 2, 3))
    print(" / ".join("".join(map(str, row)) for row in rows))
    print("Checked 48 initial triples, k = 1 through 16; every count = k + 1.")
