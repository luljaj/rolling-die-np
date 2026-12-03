"""Direct certificate checks for the rigid e_i gate and the forced-end frame."""

from port_cover import covers, DELTA
from selector_check import roll


CAP_CUP = ('156','644','551','115','244','422','113',
           '331','622','136','551','633','156')
END_FRAME = ('111515','424444','642262','311333','133115',
             '462244','626662','333533','156215','444444')


def background(y, x):
    state = (1, 2, 3)
    for _ in range(x % 4):
        state = roll(state, 'E')
    for _ in range(y % 4):
        state = roll(state, 'S')
    return state


def check_tile(core, guards, border, expected):
    h, cw = len(core), len(core[0])
    left, right = guards
    w = cw + left + right
    rows = [[int(core[y][x]) if 0 <= x < cw else background(y, x)[0]
             for x in range(-left, cw+right)] for y in range(h)]
    ports = {(h-1,x): 'S' for x in range(w)}
    ports.update({(0,x): 'N' for x in (range(w) if border=='open' else (0,1))})
    solutions = covers(rows, ports)
    assert len(solutions) == 1
    solution, = solutions
    unused = set((y,x) for y in range(h) for x in range(w))
    pairs = set()
    for top_or_bottom in ((h-1, 'S'), (0, 'N')):
        r, inward = top_or_bottom
        for c in range(w):
            if (r,c) not in unused or (r,c) not in ports:
                continue
            y, x = r, c
            # In the endpoint frame all strands can be traversed starting at a lower port.
            assert r!=0 or border=='open'
            state = background(r, c-left)
            incoming = inward
            while True:
                unused.remove((y,x))
                assert rows[y][x] == state[0]
                outgoing, = solution[y*w+x] - {incoming}
                dy, dx = DELTA[outgoing]
                ny, nx = y+dy, x+dx
                if not 0<=ny<h:
                    assert (y,x) in ports
                    if border=='open' or y==h-1:
                        assert state == background(y, x-left)
                    if border=='end' and (y,x)==(0,0):
                        assert state == (1,2,3)
                    pairs.add(frozenset(((r,c-left),(y,x-left))))
                    break
                state = roll(state, outgoing)
                incoming = {'N':'S', 'S':'N', 'E':'W', 'W':'E'}[outgoing]
                y, x = ny, nx
    assert not unused
    assert pairs==set(map(frozenset,expected)), (pairs,expected)
    return sorted(sorted(s) for s in pairs)


def main():
    for left,right in [(0,0),(0,1),(1,0),(1,1)]:
        wanted=[((0,0),(0,1)),((12,0),(12,1))]
        wanted.extend(((0,x),(12,x)) for x in range(-left,3+right) if x not in (0,1))
        pairs=check_tile(CAP_CUP,(left,right),'open',wanted)
        print('e_i',left,right,pairs)
    # Top coordinates identify the two mandatory endpoints here.
    wanted=[((0,0),(9,0)),((0,1),(9,1)),((9,2),(9,3)),((9,4),(9,5))]
    print('end frame',check_tile(END_FRAME,(0,0),'end',wanted))


if __name__=='__main__':main()
