"""Turn an embedded closed selector diagram into a die-board program by tree splicing."""

from itertools import product

from board_compiler import abstract_count, board, fixed_width, physical_path_count
from switch_logic_check import make_ribbon, prism


def paired(edges):
    return frozenset(frozenset(pair) for pair in edges)


PHYSICAL = [
    paired([(0,5), (1,2), (3,4), (6,7), (8,9)]),
    paired([(4,9), (0,1), (2,3), (5,6), (7,8)]),
]


def boundary_diagram(outside, local):
    """Remove fixed smoothings and detect any closed curve that misses all switches."""
    fixed = {}
    switches = {}
    for v, choices in local.items():
        if len(choices) == 1:
            for a, b in choices[0][1]:
                fixed[v,a], fixed[v,b] = (v,b), (v,a)
        else:
            switches[v] = choices
    unseen = set(outside)
    ends = {}
    for v in switches:
        for j in range(10):
            p = (v, j)
            if p not in unseen:
                continue
            nxt = outside[p]
            unseen.remove(p)
            while nxt in fixed:
                unseen.remove(nxt)
                nxt = fixed[nxt]
                unseen.remove(nxt)
                nxt = outside[nxt]
            unseen.remove(nxt)
            ends[p], ends[nxt] = nxt, p
    circles = 0
    while unseen:
        p = next(iter(unseen))
        while p in unseen:
            unseen.remove(p)
            p = fixed[p]
            unseen.remove(p)
            p = outside[p]
        circles += 1
    return ends, switches, circles


def one_switch(choices, first, position, events):
    """Emit a ten-ended state. Its bottom labels increase cyclically from first."""
    desired = [paired(pairs) for _, pairs in choices]
    for offset in range(10):
        mapped = [paired([((offset-a) % 10, (offset-b) % 10) for a, b in pairs])
                  for pairs in PHYSICAL]
        if set(mapped) == set(desired):
            break
    else:
        raise ValueError('The two matchings disagree with the physical switch.')
    # Five nested cups bend the top five switch inputs around its left side.
    # Across the resulting state the physical cyclic labels decrease from 4.
    start = (offset-4) % 10
    shift = (first-start) % 10
    # Enclosing cups and adjacent caps move initial outputs around the outside
    # of the state in order. No previously completed strand is ever closed.
    for i in range(shift):
        events.append(('birth', position+i))
    base = position+shift
    for i in range(5):
        events.append(('birth', base+i))
    events.append(('switch', base+5))
    for i in reversed(range(shift)):
        events.append(('death', position+i))
    return [desired.index(pairs) for pairs in mapped]


def sweep(outside, local):
    """Keep boundary ports in cyclic order around a regular neighborhood of a tree."""
    ends, switches, circles = boundary_diagram(outside, local)
    if not switches or circles:
        count = 1 if not switches and circles == 1 else 2
        return [('birth', 0), ('death', 0)] * count, []
    root = next(iter(switches))
    used = {root}
    boundary = [(root, i) for i in range(10)]
    events = []
    bits = [(root, one_switch(switches[root], 0, 0, events))]
    while len(used) < len(switches):
        for i, port in enumerate(boundary):
            v, j = ends[port]
            if v not in used:
                break
        else:
            # The unsmoothed diagram has multiple components.
            return [('birth', 0), ('death', 0)] * 2, []
        bits.append((v, one_switch(switches[v], j, i+1, events)))
        events.append(('death', i))
        boundary[i:i+1] = [(v, (j+t) % 10) for t in range(1,10)]
        used.add(v)
    # The remaining edges are disjoint arcs in the complementary disk. Every
    # nonempty linearized noncrossing matching has an adjacent matched pair.
    while boundary:
        i = next((i for i, (a,b) in enumerate(zip(boundary, boundary[1:]))
                  if ends[a] == b), None)
        if i is None:
            raise ValueError('Rotation system fails the complementary disk test.')
        events.append(('death', i))
        del boundary[i:i+2]
    return events, bits


def hc(arcs, s, n):
    def extend(path):
        if len(path) == n:
            return (path[-1],s) in arcs
        return any(extend(path + [v]) for u, v in arcs if u == path[-1] and v not in path)
    return extend([s])


def runs():
    witnesses = {}
    for size in (3, 4):
        edges, rotation = prism(size)
        tested = 0
        for mask in range(1 << len(edges)):
            arcs = {edge if mask >> i & 1 else edge[::-1] for i, edge in enumerate(edges)}
            outgoing = [[u for u in rotation[v] if (v,u) in arcs] for v in range(2*size)]
            if any(len(points) not in (1,2) for points in outgoing):
                continue
            t = next(v for v, points in enumerate(outgoing) if len(points) == 1)
            s, = outgoing[t]
            trimmed = {(v,u) for v,u in arcs if v != t and u != s}
            if any((v != t and not any(a == v for a,_ in trimmed)) or
                   (v != s and not any(b == v for _,b in trimmed)) for v in range(2*size)):
                continue
            outside, local = make_ribbon(trimmed, rotation, s, t)
            events, gates = sweep(outside, local)
            expected = hc(arcs, s, 2*size)
            found = False
            for bits in product((0,1), repeat=len(gates)):
                result = abstract_count(events, bits) == 1
                if gates:
                    choice = {v: index[b] for (v, index), b in zip(gates, bits)}
                    succ = {v: options[choice.get(v,0)][0] for v, options in local.items()}
                    visited = set()
                    point = s
                    while point != t and point not in visited:
                        visited.add(point)
                        point = succ[point]
                    assert result == (point == t and len(visited) == 2*size-1)
                found |= result
            assert found == expected
            tested += 1
            if gates and (found not in witnesses or len(events) < len(witnesses[found][0])):
                witnesses[found] = events, mask, size
        print('prism', size, 'digraphs compiled and checked', tested, flush=True)
    for found, (events, mask, size) in witnesses.items():
        width, operations = fixed_width(events)
        grid = board(width, operations)
        print('directed graph to die labels:', size, mask, 'expected', found,
              'width', width, 'height', len(grid), flush=True)
        yield found, grid


if __name__ == '__main__':
    import sys
    for yes, grid in runs():
        if '--physical' in sys.argv:
            assert bool(physical_path_count(grid)) == yes
