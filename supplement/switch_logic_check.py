"""Check actual loop pairings against independently traced directed paths on plane prisms."""

from collections import defaultdict
from itertools import product
from math import atan2, cos, pi, sin


def prism(k):
    xy = [(r * cos(2 * pi * i / k), r * sin(2 * pi * i / k))
          for r in (1, 3) for i in range(k)]
    edges = [(j + i, j + (i + 1) % k) for j in (0, k) for i in range(k)]
    edges += [(i, i + k) for i in range(k)]
    rotation = []
    for v, (x, y) in enumerate(xy):
        neighbors = [a if b == v else b for a, b in edges if v in (a, b)]
        rotation.append(sorted(neighbors, key=lambda u: -atan2(xy[u][1]-y, xy[u][0]-x)))
    return edges, rotation


def make_ribbon(arcs, rotation, s, t):
    n = len(rotation)
    incoming = [[w for w in rotation[v] if (w, v) in arcs] for v in range(n)]
    outgoing = [[w for w in rotation[v] if (v, w) in arcs] for v in range(n)]
    fingers = {}
    disk = defaultdict(list)
    for v in range(n):
        ins = incoming[v]
        if len(ins) == 2:
            a, b = ins
            if rotation[v][(rotation[v].index(a)+1) % 3] != b:
                a, b = b, a
            fingers[a, v] = [v, v+n]
            fingers[b, v] = [v+n, v]
        elif ins:
            fingers[ins[0], v] = [v, v+n]
        root_added = False
        for w in rotation[v]:
            if w in ins:
                disk[v].append((w, v, v))
                disk[v+n].append((w, v, v+n))
            elif w in outgoing[v] and not root_added:
                disk[v].append((v, v, v))
                root_added = True

    pins, local = {}, {}
    for v, outs in enumerate(outgoing):
        if not outs:
            continue
        if len(outs) == 2 and incoming[v]:
            a = rotation[v].index(incoming[v][0])
            outs = rotation[v][a+1:] + rotation[v][:a]
        contacts = [(v, v, v)]
        for w in outs:
            contacts.extend((v, w, b) for b in reversed(fingers[v, w]))
        for i, c in enumerate(contacts):
            pins[c] = ((v, 2*i), (v, 2*i+1))
        if len(outs) == 1:
            local[v] = [(outs[0], [(1, 2), (3, 4), (5, 0)])]
        else:
            local[v] = [
                (outs[0], [(0, 5), (6, 7), (8, 9), (1, 2), (3, 4)]),
                (outs[1], [(6, 1), (7, 8), (9, 0), (2, 3), (4, 5)]),
            ]
    outside = {}
    for contacts in disk.values():
        for i, c in enumerate(contacts):
            a, b = pins[c][0], pins[contacts[(i+1) % len(contacts)]][1]
            outside[a], outside[b] = b, a
    assert len(disk) == 2*n-1 and s+n not in disk and t not in local
    return outside, local


def check_instance(arcs, rotation):
    n = len(rotation)
    outs = [[u for u in rotation[v] if (v,u) in arcs] for v in range(n)]
    if any(len(x) not in (1, 2) for x in outs):
        return 0
    t = next(v for v in range(n) if len(outs[v]) == 1)
    s, = outs[t]
    trimmed = {(v,w) for v,w in arcs if v != t and w != s}
    if any(v != t and not any(a == v for a,b in trimmed) or
           v != s and not any(b == v for a,b in trimmed) for v in range(n)):
        return 0
    outside, local = make_ribbon(trimmed, rotation, s, t)
    count = 0
    for choices in product(*local.values()):
        succ, inside = {}, {}
        for v, (w, pairs) in zip(local, choices):
            succ[v] = w
            for a,b in pairs:
                inside[v,a], inside[v,b] = (v,b), (v,a)
        seen = set()
        v = s
        while v not in seen:
            seen.add(v)
            if v == t:
                break
            v = succ[v]
        is_path = v == t and len(seen) == n
        seen.clear()
        p = next(iter(outside))
        while p not in seen:
            seen.add(p)
            seen.add(inside[p])
            p = outside[inside[p]]
        assert is_path == (len(seen) == len(outside)), (arcs, choices)
        count += 1
    return count


if __name__ == "__main__":
    for k in (3, 4):
        edges, rotation = prism(k)
        tested = 0
        for mask in range(1 << len(edges)):
            arcs = {edge if mask >> i & 1 else edge[::-1] for i, edge in enumerate(edges)}
            tested += check_instance(arcs, rotation)
        print(f"{k}-prism: {tested} selector settings checked")
