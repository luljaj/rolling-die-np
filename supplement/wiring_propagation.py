"""Branch-free finite certificates using six-face tuples and synchronous deletion.

This checker is independent of port_cover.py and its three-coordinate roll code.
"""

from itertools import combinations


BASE = (1,4,2,3,5,6)  # top, north, east, south, west, bottom
DR = ((-1,0),(0,1),(1,0),(0,-1))
PERM = ((3,0,2,5,4,1),(4,1,0,3,5,2),(1,5,2,0,4,3),(2,1,5,3,0,4))
TILE = ('156','644','551','115','244','422','113','331','622','136','551','633','156')
FRAME = ('111515','424444','642262','311333','133115','462244','626662','333533','156215','444444')


def move(s,d):
    return tuple(s[k] for k in PERM[d])


def bg(r,x):
    s=BASE
    for _ in range(x%4):s=move(s,1)
    for _ in range(r%4):s=move(s,2)
    return s


def prove(rows, ports):
    h,w=len(rows),len(rows[0]); states={BASE}; queue=[BASE]
    for s in queue:
        for d in range(4):
            t=move(s,d)
            if t not in states:states.add(t);queue.append(t)
    assert len(states)==24
    domains={};neighbors={}
    for r in range(h):
        for x in range(w):
            p=(r,x);possible=[];neighbors[p]=[]
            for d,(a,b) in enumerate(DR):
                q=(r+a,x+b)
                if 0<=q[0]<h and 0<=q[1]<w:neighbors[p].append((d,q));possible.append(d)
            required=set(ports.get(p,()))
            domains[p]={(s,frozenset((*pair,*required))) for s in states if s[0]==rows[r][x]
                        for pair in combinations(possible,2-len(required))}
    totals=[]
    while True:
        totals.append(sum(map(len,domains.values())))
        updated={}
        for p,opts in domains.items():
            updated[p]=set()
            for s,edges in opts:
                if all(any(((d in edges and (d+2)%4 in f and move(s,d)==t)
                            or (d not in edges and (d+2)%4 not in f)) for t,f in domains[q])
                       for d,q in neighbors[p]):
                    updated[p].add((s,edges))
        if updated==domains:break
        domains=updated
    assert all(len(o)==1 for o in domains.values())
    return totals,{p:next(iter(opts)) for p,opts in domains.items()}


def check(core,left,right,end=False):
    h,cw=len(core),len(core[0]);w=left+cw+right
    rows=[[bg(y,x)[0] if x<0 or x>=cw else int(core[y][x]) for x in range(-left,cw+right)] for y in range(h)]
    ports={(h-1,x):(2,) for x in range(w)}
    ports.update({(0,x):(0,) for x in ((0,1) if end else range(w))})
    totals,solution=prove(rows,ports);visited=set();pairs=set()
    if end:
        assert solution[0,0][0] == BASE
    for p in ports:
        if p in visited:continue
        q=p;back,=ports[p]
        while True:
            assert q not in visited;visited.add(q)
            state,edges=solution[q];d,=edges-{back};dy,dx=DR[d];t=q[0]+dy,q[1]+dx
            if q in ports and (not end or q[0]==h-1):assert state==bg(q[0],q[1]-left)
            if not 0<=t[0]<h:
                pairs.add(frozenset((p,q)));break
            q=t;back=(d+2)%4
    assert len(visited)==h*w
    if end:
        expected=[((0,x),(h-1,x)) for x in (0,1)]+[((h-1,x),(h-1,x+1)) for x in range(2,w,2)]
    else:
        expected=[((y,left),(y,left+1)) for y in (0,h-1)]
        expected.extend(((0,x),(h-1,x)) for x in range(w) if x not in (left,left+1))
    assert pairs=={frozenset(p) for p in expected}
    print('frame' if end else f'rigid {left}{right}',totals)


if __name__=='__main__':
    for left,right in ((0,0),(0,1),(1,0),(1,1)):check(TILE,left,right)
    check(FRAME,0,0,True)
