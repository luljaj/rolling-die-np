"""Check the exact number of boundary circles for each source assignment."""

from collections import Counter
from itertools import product
from unittest.mock import patch

from sat_boards import fixtures
from source_graphs import cubic_graphs, planar_orders, test_orientations

import source_to_labels


def boundary_count(successor):
    visited = bytearray(len(successor))
    circles = 0
    for start in range(len(successor)):
        if visited[start]:
            continue
        circles += 1
        pin = start
        while not visited[pin]:
            visited[pin] = 1
            pin = successor[pin]
        assert pin == start
    return circles


def component_count(size, proxy, selected):
    """Join exactly the two edges in K for each selected source arc."""
    components = 2 * size - 1
    parent = list(range(components))

    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for tail, head, _ in selected:
        for end in (head, proxy[head]):
            a, b = root(tail), root(end)
            if a != b:
                parent[a] = b
                components -= 1
    return components


def graph_ribbon(arcs, rotations):
    # Stop the real compiler just before its plane sweep. This also retains
    # permanent or disconnected circles that the decision compiler may collapse.
    with patch.object(
        source_to_labels, "sweep", lambda outside, local: (outside, local)
    ):
        return source_to_labels.source_program(arcs, rotations)


def assignment_counts(arcs, n, outside, local):
    size = 2 * n
    # Independently recover the directed graph after splitting and cutting.
    targets = {v: set() for v in range(1, size)}
    for v in range(1, n):
        targets[2 * v].add(2 * v + 1)
    for tail, head in arcs:
        if tail != head:
            targets[2 * tail + 1].add(2 * head)
    assert set(local) == set(targets)
    proxy = {v: i for i, v in enumerate((v for v in range(size) if v != 1), size)}

    # Each boundary walk alternates an inside chord and an outside arc.
    # Starting only at even pins counts each undirected boundary circle once.
    even = {p: i for i, p in enumerate(p for p in outside if p[1] % 2 == 0)}
    assert all(outside[q] == p and (p[1] + q[1]) % 2 == 1 for p, q in outside.items())
    alternatives = []
    for v, settings in local.items():
        assert {head for head, _ in settings} == targets[v]
        options = []
        for head, chords in settings:
            assert sorted(p for chord in chords for p in chord) == list(
                range(2 * len(chords))
            )
            transitions = []
            for a, b in chords:
                assert (a + b) % 2 == 1
                if a % 2:
                    a, b = b, a
                transitions.append((even[v, a], even[outside[v, b]]))
            options.append((v, head, transitions))
        alternatives.append(options)

    for selected in product(*alternatives):
        successor = [-1] * len(even)
        for _, _, transitions in selected:
            for i, j in transitions:
                successor[i] = j
        assert -1 not in successor
        yield (
            boundary_count(successor),
            component_count(size, proxy, selected),
            selected,
        )


def compare(arcs, rotations):
    outside, local = graph_ribbon(arcs, rotations)
    counts = Counter()
    for circles, components, selected in assignment_counts(
        arcs, len(rotations), outside, local
    ):
        assert circles == 2 * components - 1, (
            arcs,
            rotations,
            selected,
            circles,
            components,
        )
        counts[circles] += 1
    return counts


def check_reversal():
    """Reverse the attachment order at one disk and detect the changed count."""
    _, arcs, rings = next(entry for entry in fixtures() if entry[0] == "cube/270")
    outside, local = graph_ribbon(arcs, rings)
    contacts = [(8, 0), (1, 4), (11, 2)]
    odd = [(v, i + 1) for v, i in contacts]
    assert [outside[p] for p in contacts] == odd[1:] + odd[:1]

    for p, q in zip(contacts, odd[-1:] + odd[:-1], strict=True):
        outside[p], outside[q] = q, p
    altered = {
        (b, c) for b, c, _ in assignment_counts(arcs, len(rings), outside, local)
    }
    assert (5, 4) in altered
    print(
        "Reversing one disk gives 5 boundaries on a selection with 4 components; expected 7."
    )


def families():
    for n in (2, 4, 6):
        for edges in cubic_graphs(n):
            orders = list(planar_orders(n, edges))
            if orders:
                yield n, edges, orders
    _, edges, rings = next(entry for entry in fixtures() if entry[0] == "cube/0")
    yield len(rings), edges, [rings, [r[::-1] for r in rings]]


def run():
    check_reversal()
    cases = 0
    spectra = Counter()
    for n, edges, orders in families():
        for arcs, _ in test_orientations(n, edges):
            for rings in orders:
                for cut in range(n):
                    renamed = [((u - cut) % n, (v - cut) % n) for u, v in arcs]
                    spectra.update(compare(renamed, rings[cut:] + rings[:cut]))
                    cases += 1
    print(f"{cases} source cases, {sum(spectra.values())} assignments", flush=True)
    print("Boundary circles and assignment counts:", sorted(spectra.items()))


if __name__ == "__main__":
    run()
