"""Decode both complete prism boards and literally roll through all 256 settings.

The supplied source is only ribbon_sweep.runs()'s finished label arrays. Band
positions and types are recovered by matching the labels, not from compiler ops.
"""

from collections import Counter
from hashlib import sha256
from itertools import product
from ribbon_sweep import runs
from wiring_propagation import BASE,FRAME,TILE,bg,move,prove


def masks_for(lines,end=False):
    rows=[list(map(int,r)) for r in lines];h=len(rows);w=len(rows[0]);ports={(h-1,x):(2,) for x in range(w)}
    ports.update({(0,x):(0,) for x in ((0,1) if end else range(w))})
    _,solution=prove(rows,ports)
    masks=[[sum(1<<d for d in solution[y,x][1]) for x in range(w)] for y in range(h)]
    if end:
        for x in (0,1):masks[0][x]^=1
    return masks


def patterns(w):
    mist=[[bg(y,x)[0] for x in range(w)] for y in range(20)]
    for p in range(w-1):
        rows=[r.copy() for r in mist[:16]];mirror=p==w-2;origin=p+1 if mirror else p
        s=bg(0,origin);new=[0,s[0],s[4] if mirror else s[2],s[3],s[1],s[2] if mirror else s[4],s[5]]
        for y,line in enumerate(TILE):
            for j,z in enumerate(line):rows[y][origin+(-j if mirror else j)]=new[int(z)]
        yield 'rigid',p,[bytes(r) for r in rows]
    for p in range(w-4):
        rows=[r.copy() for r in mist];s=bg(0,p)
        for k in range(4):
            t=move(s,2); upper=s; lower=t
            for j in range(5):
                y=5*k;x=p+j;rows[y][x]=upper[0];v=lower
                for d in range(min(5,19-y)):
                    rows[y+1+d][x]=v[0];v=move(v,2)
                upper=move(upper,1);lower=move(lower,1)
            s=t
        yield 'switch',p,[bytes(r) for r in rows]


def decode(grid):
    h=len(grid);w=len(grid[0]);rows=list(map(bytes,grid));templates=list(patterns(w))
    masks=bytearray([5])*(h*w) # N and S through inactive rows
    for x in range(w):
        side=1<<(1 if x%2==0 else 3)
        masks[x]=4|side;masks[(h-1)*w+x]=1|side
    for y,row in enumerate(masks_for(FRAME,True)):
        masks[y*w:y*w+len(row)]=bytes(row)
    rigid=masks_for(TILE);gates=[];y=12;nrigid=0
    while y<h-1:
        opts=[(k,p,len(t)) for k,p,t in templates if rows[y:y+len(t)]==t]
        assert len(opts)==1,(y,opts)
        kind,p,step=opts[0]
        if kind=='switch':gates.append((y,p))
        else:
            nrigid+=1;mirror=p==w-2;origin=p+1 if mirror else p
            for dy,row in enumerate(rigid):
                for j,m in enumerate(row):
                    if mirror:m=(m&5)|((m&2)<<2)|((m&8)>>2)
                    masks[(y+dy)*w+origin+(-j if mirror else j)]=m
        y+=step
    assert y==h-1
    return masks,gates,nrigid


def physical_settings(mask,gates,w):
    for bits in product(range(2),repeat=4*len(gates)):
        for g,(y,p) in enumerate(gates):
            for layer in range(4):
                col=4*bits[4*g+layer]
                for j in range(5):
                    if j==col:
                        top,bottom=4,1
                    else:
                        hor=1<<(1 if (j < col)==(j%2==0) else 3)
                        top=bottom=hor
                    base=(y+5*layer)*w+p+j
                    mask[base]=1|top;mask[base+w]=4|bottom
        yield bits


def move_tables():
    states=[BASE]
    for s in states:
        for d in range(4):
            t=move(s,d)
            if t not in states:states.append(t)
    assert len(states)==24
    roll=[[states.index(move(s,d)) for s in states] for d in range(4)]
    start={(s[0],d,move(s,d)[0]):i for i,s in enumerate(states) for d in range(4)}
    assert len(start)==96
    return [s[0] for s in states],roll,start


def trace(labels,w,masks,tables):
    n=len(labels);seen=bytearray(n);top,roll,start=tables;delta=(-w,1,w,-1)
    first=[next((d for d in range(4) if m&(1<<d)),None) for m in range(16)]
    onward=[[next((d for d in range(4) if d!=(entry^2) and m&(1<<d)),-1)
             for entry in range(4)] for m in range(16)]
    path_length=0;lengths=[];i=0;last_found=0
    while i!=-1:
        j=i;d=first[masks[j]];s=start[labels[i],d,labels[i+delta[d]]];initial=s;size=0
        while not seen[j]:
            assert labels[j]==top[s]
            seen[j]=1;size+=1
            if d==-1:
                assert i==0 and j==1
                path_length=size
                break
            k=j+delta[d]
            assert 0<=k<n and masks[k]&(1<<(d^2))
            assert d not in (1,3) or j//w==k//w
            s=roll[d][s];j=k;d=onward[masks[k]][d]
        else:
            assert j==i and i!=0 and s==initial
        lengths.append(size)
        i=seen.find(0,last_found);last_found=max(i,0)
    assert path_length and sum(lengths)==n
    return path_length-1,len(lengths)-1


def main():
    tables=move_tables()
    for expected,grid in runs():
        h,w=len(grid),len(grid[0]);labels=b''.join(map(bytes,grid));mask,gates,nrigid=decode(grid)
        print('decoded',w,h,'rigid',nrigid,'switches',gates,'sha256',sha256(labels).hexdigest(),flush=True)
        outcomes=Counter();good=[];alternating=[]
        for bits in physical_settings(mask,gates,w):
            steps,cycles=trace(labels,w,mask,tables)
            outcomes[cycles]+=1
            if not cycles:
                assert steps==len(labels)-1
                good.append((''.join(map(str,bits)),steps))
            if all(bits[4*g+i]!=bits[4*g+i+1] for g in range(len(gates)) for i in range(3)):
                alternating.append((''.join(map(str,bits)),steps,cycles))
        assert bool(good)==expected
        print('raw settings by detached cycle count',sorted(outcomes.items()),flush=True)
        print('alternating settings, endpoint-to-endpoint rolls and remaining cycles',alternating,flush=True)
        print('Hamiltonian settings and rolls',good,flush=True)


if __name__=='__main__':main()
