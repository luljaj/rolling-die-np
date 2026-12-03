"""Enumerate local path covers of a small labeled tile with prescribed ports."""

from itertools import combinations
from selector_check import orientations, roll


DELTA = {"N": (-1, 0), "E": (0, 1), "S": (1, 0), "W": (0, -1)}
REVERSE = {"N": "S", "E": "W", "S": "N", "W": "E"}


def covers(rows, ports, start=(1, 2, 3)):
    """All edge sets covering each cell with degree two, including subtours."""
    cells = [(r, c) for r in range(len(rows)) for c in range(len(rows[0]))]
    states = orientations(start)
    neighbors = {}
    domains = {}
    for p in cells:
        r, c = p
        near = {d: (r + dr, c + dc) for d, (dr, dc) in DELTA.items()
                if 0 <= r + dr < len(rows) and 0 <= c + dc < len(rows[0])}
        neighbors[p] = near
        required = set(ports.get(p, ""))
        domains[p] = []
        for state in states:
            if state[0] != rows[r][c]:
                continue
            usable = [d for d, (v, w) in near.items()
                      if roll(state, d)[0] == rows[v][w]]
            for pair in combinations(usable, 2 - len(required)):
                domains[p].append((state, frozenset(required.union(pair))))

    def extend(dom):
        changed = True
        while changed:
            changed = False
            for p, options in dom.items():
                for d, q in neighbors[p].items():
                    back = REVERSE[d]
                    allow_omission = any(back not in pair for state, pair in dom[q])
                    allow_states = {roll(s, back) for s, pair in dom[q] if back in pair}
                    revised = [opt for opt in options
                               if (opt[0] in allow_states if d in opt[1] else allow_omission)]
                    if not revised:
                        return
                    if len(revised) != len(options):
                        dom[p] = options = revised
                        changed = True
        pending = [p for p in cells if len(dom[p]) > 1]
        if not pending:
            if all(dom[p] for p in cells):
                yield tuple(dom[p][0][1] for p in cells)
            return
        p = min(pending, key=lambda t: len(dom[t]))
        for opt in dom[p]:
            yield from extend({**dom, p: [opt]})

    return set(extend(domains))


def parallel_elbow(width, start=(1, 2, 3)):
    states = [[None] * width for _ in range(width)]
    entry = start
    for column in range(width):
        s = entry
        corner_row = width - 1 - column
        for r in range(corner_row + 1):
            if r:
                s = roll(s, "S")
            states[r][column] = s
        for c in range(column + 1, width):
            s = roll(s, "E")
            states[corner_row][c] = s
        entry = roll(entry, "E")
    return [[s[0] for s in row] for row in states]


if __name__ == "__main__":
    for width in range(2, 10):
        rows = parallel_elbow(width)
        ports = {(0, x): "N" for x in range(width)}
        for r in range(width):
            ports[r, width - 1] = ports.get((r, width - 1), "") + "E"
        solutions = covers(rows, ports)
        print(width, len(solutions), "/".join("".join(map(str, r)) for r in rows))
