"""Read a source tour from a spanning route on the board emitted by compile_board.

Run alongside source_to_labels.py in the extracted supplement. A JSON source
has keys "arcs" and "rotations"; a route is a whitespace-separated or continuous
string of N, E, S and W. Either traversal direction is accepted.
"""
import argparse
import json
from pathlib import Path
import sys

if not (Path(__file__).resolve().parent / "source_to_labels.py").is_file():
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from board_compiler import board, fixed_width
from selector_check import roll
from source_to_labels import source_program


STEP = {"N": (-1, 0), "E": (0, 1), "S": (1, 0), "W": (0, -1)}
INVERT = str.maketrans("NESW", "SWNE")


def read_tour(arcs, rotations, route):
    arcs = [tuple(edge) for edge in arcs]
    events, gates = source_program(arcs, rotations)
    width, ops = fixed_width(events)
    rows = board(width, ops)
    route = "".join(route.split())
    if set(route) - STEP.keys() or len(route) != width * len(rows) - 1:
        raise ValueError("Expected one legal move per cell after the first")
    if route.count("E") - route.count("W") == -1:
        route = route[::-1].translate(INVERT)

    # Record where a route crosses between the two core rows, in either direction.
    sites, modes = {}, []
    y = 12
    for kind, left in ops:
        if kind == "switch":
            gate = len(modes)
            modes.append([None] * 4)
            for layer in range(4):
                for bit in (0, 1):
                    sites[y + 5 * layer, left + 4 * bit] = gate, layer, bit
        y += 20 if kind == "switch" else 16

    y = x = 0
    pose = (1, 2, 3)
    seen = bytearray(width * len(rows))
    seen[0] = 1
    if pose[0] != rows[0][0]:
        raise ValueError("Incorrect starting label")
    for direction in route:
        dy, dx = STEP[direction]
        ny, nx = y + dy, x + dx
        pose = roll(pose, direction)
        if not (0 <= ny < len(rows) and 0 <= nx < width):
            raise ValueError("Route leaves the board")
        cell = ny * width + nx
        if seen[cell] or pose[0] != rows[ny][nx]:
            raise ValueError("Repeated cell or illegal top label")
        seen[cell] = 1
        if dy:
            crossing = sites.get((min(y, ny), x))
            if crossing is not None:
                gate, layer, bit = crossing
                if modes[gate][layer] is not None:
                    raise ValueError("Two rungs used in one core")
                modes[gate][layer] = bit
        y, x = ny, nx
    if (y, x) != (0, 1) or not all(seen):
        raise ValueError("Route fails to span between the frame endpoints")

    choice = {}
    for (split_vertex, physical_to_logical), bits in zip(gates, modes, strict=True):
        if split_vertex % 2 != 1 or bits not in ([0, 1, 0, 1], [1, 0, 1, 0]):
            raise ValueError("Invalid switch mode")
        choice[split_vertex // 2] = physical_to_logical[bits[0]]

    # The split out-half orders its outgoing corridors clockwise after the
    # incoming group. With two outgoing arcs there is just one incoming arc.
    n = len(rotations)
    if n == 1 and (0, 0) in arcs:
        return [0, 0]
    retained = {}
    for i, (tail, head) in enumerate(arcs):
        if tail != head:
            retained.setdefault((tail, head), i)
    keep = set(retained.values())
    succ = []
    for v, rotation in enumerate(rotations):
        ring = [i for i in rotation if i in keep]
        first_in = next(j for j, i in enumerate(ring) if arcs[i][1] == v)
        order = ring[first_in + 1:] + ring[:first_in]
        targets = [arcs[i][1] for i in order if arcs[i][0] == v]
        if len(targets) != 1 and v not in choice:
            raise ValueError("Missing outgoing choice")
        succ.append(targets[choice.get(v, 0)])
    tour = [0]
    for _ in range(n):
        tour.append(succ[tour[-1]])
    if tour[-1] != 0 or len(set(tour[:-1])) != n:
        raise ValueError("Read-back fails to give a Hamiltonian cycle")
    return tour


def demo():
    # The explainer's s, a, t are vertices 0, 1, 2. Arc 3 closes the tour.
    from label_only_check import count_paths
    from prism_physical import decode, physical_settings
    from source_to_labels import compile_board

    arcs = [(0, 1), (1, 2), (0, 2), (2, 0)]
    rings = [[0, 2, 3], [0, 1], [1, 3, 2]]
    grid = compile_board(arcs, rings)
    width = len(grid[0])
    mask, positions, _ = decode(grid)
    covers, paths = count_paths(grid)
    found = 0
    for _ in physical_settings(mask, positions, width):
        at, back, route = 0, 0, []
        while remaining := mask[at] & ~back:
            if remaining.bit_count() != 1:
                raise ValueError("Invalid demonstration path")
            d = remaining.bit_length() - 1
            route.append("NESW"[d])
            at += (-width, 1, width, -1)[d]
            back = 1 << (d ^ 2)
        if len(route) == len(mask) - 1:
            moves = "".join(route)
            tour = read_tour(arcs, rings, moves)
            assert tour == read_tour(arcs, rings, moves[::-1].translate(INVERT))
            print(f"{len(route)} rolls; decoded tour {tour}")
            found += 1
    assert found == paths == 1
    print(f"{width} x {len(grid)}; {covers} local covers; {paths} spanning path")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path, nargs="?")
    cli.add_argument("route", type=Path, nargs="?")
    args = cli.parse_args()
    if args.source is None and args.route is None:
        demo()
    elif args.source is None or args.route is None:
        cli.error("Pass both a source and a route, or neither to run the example")
    else:
        data = json.loads(args.source.read_text(encoding="utf-8"))
        print(read_tour(data["arcs"], data["rotations"], args.route.read_text()))
