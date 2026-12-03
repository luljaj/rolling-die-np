"""Produce a full die board from a plane directed Hamiltonian-cycle instance.

arcs[e] is (tail, head). rotations[v] lists incident arc indices clockwise.
The source has total degree at most three and its embedding is supplied.
"""

from board_compiler import board, fixed_width
from ribbon_sweep import sweep
from switch_logic_check import make_ribbon


def source_program(arcs, rotations):
    """Return the sweep instructions and the local switch-to-choice maps."""
    no = [('birth', 0), ('death', 0)] * 2, []
    yes = [('birth', 0), ('death', 0)], []
    n = len(rotations)
    if n <= 1:
        return yes if n == 1 and (0, 0) in arcs else no

    # For n > 1, loops do not occur on Hamiltonian cycles. Multiple copies
    # of one directed arc give the same possible successor and predecessor.
    retained = {}
    for index, (tail, head) in enumerate(arcs):
        if tail != head:
            retained.setdefault((tail, head), index)
    kept = set(retained.values())

    # Split v into in(v) -> out(v). This separates antiparallel incidences
    # before using a rotation representation indexed by neighboring vertices.
    # In degree three the incoming and outgoing contacts are each consecutive.
    # Starting the cyclic order at the new bridge fixes where each fan goes.
    edges = {(2*v, 2*v+1) for v in range(n)}
    edges.update((2*tail+1, 2*head) for tail, head in retained)
    rings = []
    for v, original in enumerate(rotations):
        circle = [e for e in original if e in kept]
        arriving = [e for e in circle if arcs[e][1] == v]
        leaving = [e for e in circle if arcs[e][0] == v]
        if not arriving or not leaving:
            return no
        for incoming, others, bridge in ((True, leaving, 2*v+1),
                                          (False, arriving, 2*v)):
            start = circle.index(others[0])
            order = circle[start+1:] + circle[:start]
            neighbors = [2*arcs[e][0]+1 if incoming else 2*arcs[e][1]
                         for e in order if e not in others]
            rings.append([bridge, *neighbors])

    # The only way to visit either split half is to traverse its bridge.
    # Cutting the bridge of vertex zero fixes t=0 and s=1.
    edges.remove((0, 1))
    exterior, local = make_ribbon(edges, rings, 1, 0)
    return sweep(exterior, local)


def compile_board(arcs, rotations):
    events, _ = source_program(arcs, rotations)
    width, operations = fixed_width(events)
    return board(width, operations)


if __name__ == '__main__':
    from itertools import product
    from board_compiler import abstract_count
    from ribbon_sweep import hc
    from switch_logic_check import prism

    decisions = 0
    for size in (3, 4):
        edges, neighbors = prism(size)
        ids = {frozenset(edge): i for i, edge in enumerate(edges)}
        rings = [[ids[frozenset((u,v))] for v in ring]
                 for u, ring in enumerate(neighbors)]
        for orientations in product((False, True), repeat=len(edges)):
            arcs = [edge if keep else edge[::-1]
                    for edge, keep in zip(edges, orientations)]
            events, gates = source_program(arcs, rings)
            answer = any(abstract_count(events, bits) == 1
                         for bits in product((0,1), repeat=len(gates)))
            assert answer == hc(set(arcs), 0, len(rings))
            decisions += 1
    for arcs in ([(0,1), (1,0), (0,1)], [(0,1)]*3):
        # A two-vertex embedded multigraph with three parallel corridors.
        events, gates = source_program(arcs, [[0,1,2], [2,1,0]])
        assert not gates
        assert (abstract_count(events, ()) == 1) == ((1,0) in arcs)
    print(decisions, 'source orientations and two plane multigraphs checked')
