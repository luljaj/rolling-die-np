"""Exhaust spanning paths using the printed labels; no wiring templates or modes."""

from array import array
from collections import deque
from itertools import combinations


# Each orientation lists top, north, east, south, west, bottom face labels.
# A roll shows the old face on the side opposite the direction of motion.
START = (1,4,2,3,5,6)
ROLL = ((3,0,2,5,4,1), (4,1,0,3,5,2), (1,5,2,0,4,3), (2,1,5,3,0,4))
ALL = 65535
WITH = [sum(1 << mask for mask in range(16) if mask & (1 << d)) for d in range(4)]


def possible_turns():
    states = [START]
    for state in states:
        for order in ROLL:
            other = tuple(state[i] for i in order)
            if other not in states:
                states.append(other)
    edge_states = {}
    for state in states:
        for d in range(4):
            key = state[0], d, state[ROLL[d][0]]
            assert key not in edge_states
            edge_states[key] = state
    assert len(states) == 24 and len(edge_states) == 96
    return edge_states


def count_paths(rows):
    h, w = len(rows), len(rows[0])
    stride = w + 2
    label = bytearray(stride * (h+2))
    cells = []
    for y, row in enumerate(rows, 1):
        a = y*stride+1
        label[a:a+w] = bytes(row)
        cells.extend(range(a,a+w))
    step = (-stride,1,stride,-1)
    edge_states = possible_turns()
    domain = array('H', [1]) * len(label)
    cache = {}
    forced = []
    for p in cells:
        key = (label[p],) + tuple(label[p+s] for s in step)
        if key not in cache:
            options = [edge_states.get((key[0],d,key[1+d])) for d in range(4)]
            ends = sum(1 << (1 << d) for d in range(4) if options[d] is not None)
            turns = sum(1 << ((1 << a) | (1 << b)) for a,b in combinations(range(4),2)
                        if options[a] is not None and options[a] == options[b])
            cache[key] = ends, turns
        ends, turns = cache[key]
        if not turns:
            forced.append(p)
        domain[p] = turns or ends
    # These test inputs force both endpoints by adjacent labels alone.
    assert forced == cells[:2] and all(domain[p] for p in cells)
    first, last = forced

    def propagate(current, changed):
        queue = deque(changed)
        while queue:
            p = queue.popleft()
            for d,s in enumerate(step):
                q = p+s
                if not label[q]:
                    continue
                prior = current[q]
                if current[p] & WITH[d] == 0:
                    allowed = ALL ^ WITH[d^2]
                elif current[p] & (ALL ^ WITH[d]) == 0:
                    allowed = WITH[d^2]
                else:
                    continue
                fresh = prior & allowed
                if not fresh:
                    return False
                if fresh != prior:
                    current[q] = fresh
                    queue.append(q)
        return True

    def spanning(current):
        p = first
        reverse = 0
        visited = 1
        while p != last:
            edges = (current[p].bit_length()-1) & ~reverse
            assert edges and edges & (edges-1) == 0
            d = edges.bit_length()-1
            p += step[d]
            reverse = 1 << (d^2)
            visited += 1
        return visited == len(cells)

    if not propagate(domain, cells):
        return 0,0
    unsettled = [p for p in cells if domain[p] & (domain[p]-1)]

    def enumerate_covers(current, k):
        while k < len(unsettled) and current[unsettled[k]].bit_count() == 1:
            k += 1
        if k == len(unsettled):
            return 1, int(spanning(current))
        p = unsettled[k]
        choices = current[p]
        covers = paths = 0
        while choices:
            option = choices & -choices
            choices -= option
            child = current[:]
            child[p] = option
            if propagate(child, [p]):
                complete, connected = enumerate_covers(child,k+1)
                covers += complete
                paths += connected
        return covers, paths

    return enumerate_covers(domain,0)


if __name__ == '__main__':
    from ribbon_sweep import runs
    for expected, printed in runs():
        covers, paths = count_paths(printed)
        print(len(printed[0]), len(printed), 'local covers:', covers, 'spanning paths:', paths, flush=True)
        assert bool(paths) == expected
