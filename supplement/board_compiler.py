"""Compile a planar sweep word to a fully labeled rolling-die rectangle.

Input events (name, index) are 'birth', 'death' and 'switch' in sweep order.
A birth inserts two adjacent lanes at the index; a death caps the adjacent pair.
The switch has five inputs and five outputs in the dense-wiring convention.
The final death caps the two remaining strands. No external state is specified.
"""

from itertools import product
from port_cover import covers, DELTA
from rigid_tiles import CAP_CUP, END_FRAME, background
from selector_check import roll


def plat_word(mates):
    """Produce any specified noncrossing matching starting at the standard plat."""
    ops = []

    def fill(lo, hi):
        if lo == hi:
            return
        mate = mates[lo]
        if not lo < mate < hi or (mate-lo)%2 != 1 or mates[mate] != lo:
            raise ValueError('Port pairing is not noncrossing.')
        # Grow the outer arc from lo, joining a fresh adjacent standard pair each time.
        ops.extend(('rigid', j) for j in range(lo+1, mate, 2))
        fill(lo+1, mate)
        fill(mate+1, hi)

    fill(0, len(mates))
    return ops


def plat_diagram(top, switches, bottom):
    """Compile one row of disjoint selector intervals with prescribed planar caps."""
    width=len(top)
    if len(bottom)!=width or width%2 or width<6:
        raise ValueError('The two plats need equal even width, at least six.')
    starts=sorted(switches)
    if any(i<0 or i+5>width for i in starts) or any(j-i<5 for i,j in zip(starts,starts[1:])):
        raise ValueError('Selector intervals overlap or leave the drawing.')
    operations=plat_word(top)+[('switch',i) for i in starts]+plat_word(bottom)[::-1]
    return board(width,operations)


def fixed_width(events):
    active = 0
    maximum = 0
    for kind, i in events:
        if kind == 'birth' and 0 <= i <= active:
            active += 2
        elif kind == 'death' and 0 <= i < active-1:
            active -= 2
        elif kind == 'switch' and 0 <= i <= active-5:
            pass
        else:
            raise ValueError((kind, i, active))
        maximum = max(maximum, active)
    if active or not events or events[-1] != ('death', 0):
        raise ValueError('Sweep must close with a death on the last two lanes.')
    width = max(6, maximum)
    operations = []
    for kind, i in events[:-1]:
        if kind == 'birth':
            # Take dormant positions active, active+1 to desired i, i+1.
            operations.extend(('rigid', j) for j in range(active-1, i-1, -1))
            active += 2
        elif kind == 'death':
            operations.append(('rigid', i))
            operations.extend(('rigid', j) for j in range(i+1, active-1))
            active -= 2
        else:
            operations.append((kind, i))
    assert active == 2
    # From the lower plat upwards, each odd generator extends the outside arc.
    operations.extend(('rigid', j) for j in range(1, width-2, 2))
    return width, operations


def rename(origin, mirror=False):
    top, east, south = background(0, origin)
    if mirror:
        east = 7-east
    values = [0, top, east, south, 7-south, 7-east, 7-top]
    return values


def board(width, ops):
    height = 13 + sum(16 if k=='rigid' else 20 for k,_ in ops)
    rows = [[background(y,x)[0] for x in range(width)] for y in range(height)]
    for y,line in enumerate(END_FRAME):
        rows[y][:6] = map(int,line)
    y0 = 12
    for kind, a in ops:
        if kind=='rigid':
            mirror = a+2 >= width
            x0 = a+1 if mirror else a
            step = -1 if mirror else 1
            mapping = rename(x0,mirror)
            for y,line in enumerate(CAP_CUP):
                for j,z in enumerate(line):
                    rows[y0+y][x0+step*j] = mapping[int(z)]
            y0 += 16
        else:
            assert kind=='switch' and 0 <= a <= width-5
            s=background(0,a)
            for layer in range(4):
                t=roll(s,'S'); top=s; bottom=t
                for j in range(5):
                    x=a+j; y=y0+5*layer
                    rows[y][x]=top[0]
                    vertical=bottom
                    for d in range(5):
                        if y+1+d < height:
                            rows[y+1+d][x]=vertical[0]
                        vertical=roll(vertical,'S')
                    top=roll(top,'E');bottom=roll(bottom,'E')
                s=t
            y0+=20
    return rows


def abstract_count(events, choices):
    parent=[]
    def fresh():
        v=len(parent);parent.append(v);return v
    def root(a):
        while a!=parent[a]:
            parent[a]=parent[parent[a]];a=parent[a]
        return a
    def join(a,b):parent[root(a)]=root(b)
    active=[]; choices=iter(choices)
    for kind,i in events:
        if kind=='birth':
            u,v=fresh(),fresh();join(u,v);active[i:i]=[u,v]
        elif kind=='death':
            join(active[i],active[i+1]);del active[i:i+2]
        else:
            top=active[i:i+5];bottom=[fresh() for _ in range(5)]
            mode=next(choices)
            if mode:top,bottom=top[::-1],bottom[::-1]
            join(top[1],top[2]);join(top[3],top[4]);join(top[0],bottom[4]);join(bottom[0],bottom[1]);join(bottom[2],bottom[3]);
            active[i:i+5]=bottom[::-1] if mode else bottom
    assert not active
    return len({root(v) for v in range(len(parent))})


def physical_path_count(rows):
    # The two graph-theoretic degree-one cells force both endpoints before this call.
    assert rows[0][:3] == [1,1,1]
    ports = {(0,0):'N',(0,1):'N'}
    h,w=len(rows),len(rows[0]);count=0
    for cand in covers(rows,ports):
        current=(0,0);prev='N';length=0
        while True:
            y,x=current;length+=1
            d,=cand[y*w+x]-{prev};dy,dx=DELTA[d]
            if y+dy<0:break
            prev={'N':'S','S':'N','W':'E','E':'W'}[d];current=y+dy,x+dx
        assert current==(0,1)
        count+=length==h*w
    return count


if __name__=='__main__':
    examples={
        'one circle':[('birth',0),('death',0)],
        'two circles':[('birth',0),('birth',2),('death',2),('death',0)],
        'nested birth':[('birth',0),('birth',1),('death',0),('death',0)],
    }
    # Input/output caps at different indices test both the binary choice and its framing.
    for death in range(5):
        examples['switch '+str(death)]=[('birth',0),('birth',2),('birth',4),
            ('switch',1),('death',death),('death',0),('death',0)]
    for pos in (0,1):
        examples['one surviving switch mode '+str(pos)]=[('birth',0),('birth',0),
            ('birth',0),('switch',pos),('death',1),('death',1),('death',0)]
    for name,events in examples.items():
        width,ops=fixed_width(events);rows=board(width,ops)
        expected=sum(abstract_count(events,bits)==1 for bits in product((0,1),repeat=sum(k=='switch' for k,_ in events)))
        actual=physical_path_count(rows)
        print(name,len(rows),width,expected,actual,flush=True)
        assert expected==actual
