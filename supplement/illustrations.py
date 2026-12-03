"""Draw the mathematical figures and the one-page explanation (Python + ReportLab)."""
import math
from pathlib import Path
import sys

from reportlab.lib.colors import HexColor, white
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

HERE = Path(__file__).resolve().parent
# In the supplement the verification modules are adjacent; in the private
# research tree they are one directory up.
sys.path.insert(0, str(HERE if (HERE / "wiring_propagation.py").exists() else HERE.parent))
from wiring_propagation import FRAME, TILE, prove

INK = HexColor("#172d36")
SUB = HexColor("#405765")
TEAL = HexColor("#006a65")
TEAL_FILL = HexColor("#d1ebe4")
RED = HexColor("#944224")
RED_FILL = HexColor("#f5deca")
GRID = HexColor("#bbcbc9")
PAPER = HexColor("#f5f8f7")


def label(c, x, y, s, size=9, font="Helvetica", color=INK, align="center"):
    c.setFillColor(color)
    c.setFont(font, size)
    {"left": c.drawString, "center": c.drawCentredString, "right": c.drawRightString}[align](x, y, s)


def paragraph(c, x, top, width, s, size=12, lead=16, font="Helvetica", color=INK):
    style = ParagraphStyle("body", fontName=font, fontSize=size, leading=lead, textColor=color)
    p = Paragraph(s, style)
    _, h = p.wrap(width, 1000)
    p.drawOn(c, x, top - h)
    return top - h


def line(c, coordinates, color=INK, weight=1.5):
    p = c.beginPath()
    p.moveTo(*coordinates[0])
    for xy in coordinates[1:]:
        p.lineTo(*xy)
    c.setStrokeColor(color)
    c.setLineWidth(weight)
    c.setLineJoin(1)
    c.setLineCap(1)
    c.drawPath(p)


def curve(c, start, control1, control2, end, color=INK, weight=1.5):
    c.setStrokeColor(color)
    c.setLineWidth(weight)
    c.setLineCap(1)
    c.bezier(*start, *control1, *control2, *end)


def dot(c, x, y, radius, color):
    c.setFillColor(color)
    c.circle(x, y, radius, fill=1, stroke=0)


def arrow(c, a, b, color=INK, inset=0, weight=1.6):
    dx, dy = b[0] - a[0], b[1] - a[1]
    length = math.hypot(dx, dy)
    u, v = dx / length, dy / length
    x, y = b[0] - inset * u, b[1] - inset * v
    line(c, [(a[0] + inset*u, a[1] + inset*v), (x, y)], color, weight)
    p = c.beginPath()
    p.moveTo(x, y)
    p.lineTo(x - 6*u + 2.7*v, y - 6*v - 2.7*u)
    p.lineTo(x - 6*u - 2.7*v, y - 6*v + 2.7*u)
    p.close()
    c.setFillColor(color)
    c.drawPath(p, fill=1, stroke=0)


def source(c, x, y, scale=1):
    c.saveState()
    c.translate(x, y)
    c.scale(scale, scale)
    pts = {"s": (12, 12), "a": (58, 53), "t": (104, 12)}
    for u, v in [("s", "a"), ("a", "t"), ("s", "t")]:
        arrow(c, pts[u], pts[v], TEAL if u == "s" and v == "a" else RED if u == "s" else INK, 10)
    for u, (px, py) in pts.items():
        dot(c, px, py, 8, INK)
        label(c, px, py-3, u, 10, "Times-Italic", white)
    c.restoreState()


def neighborhood(c, x, y, good, scale=1):
    c.saveState()
    c.translate(x, y)
    c.scale(scale, scale)
    pos = {"s": (12, 44), "a": (145, 44), "t": (78, 83), "t'": (78, 5), "a'": (78, 61)}
    edges = [("a", "t"), ("a", "t'")] + ([("s", "a"), ("s", "a'")] if good else [("s", "t"), ("s", "t'")])
    edge_color, fill = (TEAL, TEAL_FILL) if good else (RED, RED_FILL)
    for color, weight, radius in [(edge_color, 12, 8), (fill, 9.4, 6.7)]:
        for a, b in edges:
            line(c, [pos[a], pos[b]], color, weight)
        for a, b in pos.values():
            dot(c, a, b, radius, color)
    for k, (px, py) in pos.items():
        label(c, px, py-2.6, k, 8.2, "Helvetica-Bold")
    c.restoreState()


def graph_figure(c):
    label(c, 66, 102, "Cut source graph", 9, "Helvetica-Bold")
    label(c, 235, 102, "Choose s to a", 9, "Helvetica-Bold", TEAL)
    label(c, 411, 102, "Choose s to t", 9, "Helvetica-Bold", RED)
    source(c, 10, 19)
    neighborhood(c, 159, 13, True, .96)
    neighborhood(c, 336, 13, False, .96)
    label(c, 66, 2, "The arc a to t is fixed.", 8.2)
    label(c, 235, 2, "A tree has one outline.", 8.2)
    label(c, 411, 2, "A ring and a disk have three.", 8.2)


def selector_panel(c, x, y, first, size=18, rows=("33333", "15621", "45324", "66666")):
    # The digits are inset and the edges run through cell centers.
    # first is the through column 0 or 4. All other pairs are consecutive.
    c.saveState()
    c.translate(x, y)
    for r, digits in enumerate(rows):
        for j, digit in enumerate(digits):
            yy = (3-r)*size
            c.setFillColor(PAPER if r in (0, 3) else white)
            c.setStrokeColor(GRID)
            c.setLineWidth(.55)
            c.rect(j*size, yy, size, size, fill=1, stroke=1)
    color = TEAL
    cx = lambda j: (j+.55)*size
    cy = lambda r: (3.4-r)*size
    for j in range(5):
        top, bottom = 4.13*size, -.13*size
        line(c, [(cx(j), top),(cx(j), cy(1))], color, size*.083)
        line(c, [(cx(j), cy(2)),(cx(j), bottom)], color, size*.083)
    line(c, [(cx(first),cy(1)),(cx(first),cy(2))], color, size*.083)
    others = [j for j in range(5) if j != first]
    for r in (1, 2):
        for a, b in zip(others[::2], others[1::2]):
            line(c, [(cx(a),cy(r)),(cx(b),cy(r))], color, size*.083)
    for r, digits in enumerate(rows):
        for j, digit in enumerate(digits):
            label(c, (j+.21)*size, (3.56-r)*size, digit, size*.43, "Helvetica-Bold")
    c.restoreState()


def core_figure(c):
    label(c, 114, 96, "L  |  left column crosses", 9, "Helvetica-Bold")
    label(c, 346, 96, "R  |  right column crosses", 9, "Helvetica-Bold")
    selector_panel(c, 62, 4, 0, size=21)
    selector_panel(c, 294, 4, 4, size=21)


def contact_panels(c):
    # Doubled incoming corridors. The gap between incoming arcs houses the proxy.
    label(c, 76, 102, "Two arcs enter u", 9, "Helvetica-Bold")
    for yy in (79, 69):
        line(c, [(4, yy),(23, yy)], SUB, 2)
    for yy in (34, 24):
        line(c, [(4, yy),(23, yy)], SUB, 2)
    for p, ctrl1, ctrl2, end in [
        ((23,79),(58,79),(76,94),(105,52)), ((23,24),(58,24),(76,9),(105,52)),
        ((23,69),(45,69),(43,58),(56,52)), ((23,34),(45,34),(43,46),(56,52))
    ]:
        curve(c,p,ctrl1,ctrl2,end,TEAL,2.1)
    line(c, [(105,52),(137,52)], TEAL, 2.1)
    for p, name in [((56,52),"u'"),((105,52),"u")]:
        dot(c,*p,8,TEAL)
        label(c,p[0],p[1]-2.8,name,8.5,"Helvetica-Bold",white)
    label(c, 76, 1, "Inner fingers meet at the copy.", 8)
    for col, alt in [(171,False),(338,True)]:
        w, h, y = 107, 53, 24
        c.setLineWidth(.8)
        c.setStrokeColor(GRID)
        c.rect(col,y,w,h,stroke=1)
        top_x = [col+8+22.7*j for j in range(5)]
        pins = list(zip(top_x,[y+h]*5)) + list(zip(reversed(top_x),[y]*5))
        pairs = [(0,5),(1,2),(3,4),(6,7),(8,9)] if not alt else [(4,9),(0,1),(2,3),(5,6),(7,8)]
        for a,b in pairs:
            (xa,ya),(xb,yb)=pins[a],pins[b]
            if ya == yb:
                d = -18 if ya>y else 18
                curve(c,(xa,ya),(xa,ya+d),(xb,yb+d),(xb,yb),TEAL,1.7)
            else:
                mid=(ya+yb)/2
                curve(c,(xa,ya),(xa,mid),(xb,mid),(xb,yb),TEAL,1.7)
        for j,(px,py) in enumerate(pins):
            label(c, px, py+(3 if j<5 else -9),str(j),7.2,"Helvetica-Bold")
        for j in (0,2,6,8):
            a,b=pins[j],pins[j+1]
            line(c,[(.8*a[0]+.2*b[0],a[1]),(.2*a[0]+.8*b[0],a[1])],RED,2.8)
        line(c,[(col+w,y+11),(col+w,y+h-11)],RED,2.8)
        label(c, col+w+2, y+h*.5-2,"root",7.2,"Helvetica",RED,"left")
        label(c,col+w/2,102,"RLRL" if alt else "LRLR",9,"Helvetica-Bold")
        label(c,col+w/2,1,"Gaps 4, 6, 8 join." if alt else "Gaps 0, 2, 4 join.",8)


def sweep_figure(c):
    label(c, 82, 102, "Turn five inputs into outputs", 9, "Helvetica-Bold")
    ys, top = 28, 52
    xleft = [9+13*j for j in range(5)]
    xright = [80+13*j for j in range(5)]
    for j, a in enumerate(xleft):
        b = xright[4-j]
        h = 91-6*j
        line(c,[(a,15),(a,h-4)],TEAL,1.4)
        curve(c,(a,h-4),(a,h),(a,h),(a+4,h),TEAL,1.4)
        line(c,[(a+4,h),(b-4,h)],TEAL,1.4)
        curve(c,(b-4,h),(b,h),(b,h),(b,h-4),TEAL,1.4)
        line(c,[(b,h-4),(b,top)],TEAL,1.4)
        line(c,[(b,ys),(b,15)],TEAL,1.4)
    c.setFillColor(TEAL_FILL)
    c.setStrokeColor(TEAL)
    c.rect(xright[0]-4,ys,xright[-1]-xright[0]+8,top-ys,fill=1,stroke=1)
    label(c,106,37,"switch",8.5,"Helvetica-Bold")
    for x,j in zip(xleft+xright,[4,3,2,1,0,9,8,7,6,5]):
        label(c,x,3,str(j),8)
    label(c,245,102,"Slide a cup one lane left",9,"Helvetica-Bold")
    a,b,d=214,242,270
    line(c,[(a,93),(a,45)],TEAL,2)
    curve(c,(b,67),(b,88),(d,88),(d,67),TEAL,2)
    line(c,[(b,67),(b,45)],TEAL,2)
    line(c,[(d,67),(d,15)],TEAL,2)
    curve(c,(a,45),(a,29),(b,29),(b,45),TEAL,2)
    curve(c,(a,15),(a,35),(b,35),(b,15),TEAL,2)
    c.setStrokeColor(GRID)
    c.setLineWidth(.7)
    c.setDash(2,2)
    c.rect(a-7,24,d-a+14,27,fill=0,stroke=1)
    c.setDash()
    label(c,245,3,"Dashed box is one rigid operation.",7.7)
    label(c,394,102,"Use the entire bottom bank",9,"Helvetica-Bold")
    xs=[329+18*i for i in range(8)]
    for i in range(2,8,2):
        a,b=xs[i:i+2]
        curve(c,(a,54),(a,81),(b,81),(b,54),TEAL,1.7)
    for a in xs[:2]:
        line(c,[(a,83),(a,54)],TEAL,1.7)
    for i in (1,3,5):
        a,b=xs[i:i+2]
        curve(c,(a,54),(a,29),(b,29),(b,54),INK,1.7)
    a,b=xs[0],xs[-1]
    curve(c,(a,54),(a,10),(b,10),(b,54),INK,1.7)
    label(c,394,3,"Black matching joins the two free ends.",7.7)


def tile_figure(c):
    for tile, ox, oy, frame in [(TILE,40,4,False),(FRAME,265,25,True)]:
        h,w=len(tile),len(tile[0])
        ports={(h-1,x):(2,) for x in range(w)}
        ports.update({(0,x):(0,) for x in ((0,1) if frame else range(w))})
        _,solution=prove([list(map(int,row)) for row in tile],ports)
        sz=11.5
        cx=lambda j:ox+(j+.66)*sz
        cy=lambda i:oy+(h-i-.69)*sz
        for y in range(h):
            for x in range(w):
                c.setFillColor(PAPER if y%2 else white)
                c.setStrokeColor(GRID)
                c.setLineWidth(.4)
                c.rect(ox+x*sz,oy+(h-1-y)*sz,sz,sz,fill=1,stroke=1)
        for (y,x),(_,dirs) in solution.items():
            if 1 in dirs: line(c,[(cx(x),cy(y)),(cx(x+1),cy(y))],TEAL,1.15)
            if 2 in dirs: line(c,[(cx(x),cy(y)),(cx(x),cy(y+1) if y<h-1 else oy-2)],TEAL,1.15)
            if y==0 and 0 in dirs:
                if frame: dot(c,cx(x),cy(y),2.45,RED)
                else: line(c,[(cx(x),cy(y)),(cx(x),oy+h*sz+2)],TEAL,1.15)
            label(c,ox+(x+.25)*sz,oy+(h-y-.48)*sz,tile[y][x],7.7,"Helvetica-Bold")
        tx=ox+w*sz+11
        label(c,tx,oy+h*sz-10,"END FRAME" if frame else "RIGID TILE",8.1,"Helvetica-Bold",TEAL,"left")
        texts=["Six columns, ten rows.","Dots are the path ends.","Pair lower lanes 2,3","and 4,5. Lanes 0 and 1","lead up to the dots."] if frame else ["Three columns,","thirteen rows.","Pair lanes 0,1 at","each end. Lane 2","passes through."]
        for i,s in enumerate(texts):label(c,tx,oy+h*sz-27-i*11,s,8.3,"Helvetica",INK,"left")


def make_figure(name, width, height, draw):
    dest = HERE / "figures"
    dest.mkdir(exist_ok=True)
    c = Canvas(str(dest / (name + ".pdf")), pagesize=(width,height), invariant=1)
    c.setTitle(name.replace("-"," "))
    draw(c)
    c.showPage()
    c.save()


def explainer():
    c=Canvas(str(HERE / "explainer.pdf"),pagesize=letter,invariant=1)
    c.setTitle("Why one die route means one graph tour")
    label(c,38,751,"TOPP 68   /   ROLLING A DIE",9,"Helvetica-Bold",TEAL,"left")
    label(c,38,708,"Why one die route means one graph tour",27.7,"Times-Bold",INK,"left")
    paragraph(c,38,690,535,"Every square gives the number that must be on top. Deciding whether one rolling die can visit them all exactly once is NP-complete. Here is how a graph tour becomes a die route.",12.5,17)
    line(c,[(38,642),(574,642)],GRID,.8)
    source(c,41,547,1.22)
    label(c,202,612,"Start with three towns",17,"Times-Bold",INK,"left")
    paragraph(c,202,602,367,"A tour must take the return arrow <i>t</i> to <i>s</i>. Set it aside. To reach <i>t</i> from <i>s</i>, choose the first arrow. The arrow from <i>a</i> to <i>t</i> is fixed.",11.5,15.3)
    paragraph(c,38,544,536,"Give each possible destination a copy, marked with a prime. For each chosen arrow, draw strips from its tail to <i>both</i> its destination and the copy. Thicken the towns into disks. Now trace the edges of the shaded shape.",11.5,15.3)
    label(c,39,475,"Good choice",15,"Times-Bold",TEAL,"left")
    label(c,306,475,"Bad choice",15,"Times-Bold",RED,"left")
    label(c,39,458,"s goes to a. Then a goes to t.",10.5,"Helvetica",INK,"left")
    label(c,306,458,"s goes straight to t. So does a.",10.5,"Helvetica",INK,"left")
    neighborhood(c,60,327,True,1.31)
    neighborhood(c,327,327,False,1.31)
    paragraph(c,38,310,250,"<b>One outline.</b> Start at the rim of <i>s</i>. Your finger goes around all four branches and returns to the start. The arrows give the tour <i>s, a, t, s</i>.",11.15,14.1)
    paragraph(c,306,310,262,"<b>Three outlines.</b> Trace the outside of the ring, then its inside. The untouched copy <i>a'</i> has a rim of its own. One continuous route cannot trace all three.",11.15,14.1)
    paragraph(c,38,249,536,"The board cuts one rim open. A single rim becomes a path through every square. Three rims leave two closed loops behind.",10.9,13.8,font="Helvetica-Bold")
    line(c,[(38,213),(574,213)],GRID,.8)
    label(c,38,191,"Where the die makes this choice",17.5,"Times-Bold",INK,"left")
    from source_to_labels import compile_board
    board = compile_board([(0,1),(1,2),(0,2),(2,0)], [[0,2,3],[0,1],[1,3,2]])
    patch = ["".join(map(str,row[9:14])) for row in board[587:591]]
    assert patch == ["33333", "56215", "46314", "22222"]
    selector_panel(c,44,44,0,size=31,rows=patch)
    label(c,122,26,"Actual board, rows 588–591, columns 10–14.",8.1,"Helvetica",SUB)
    paragraph(c,227,177,347,"The five 3s along the top force vertical rolls: a roll always changes the top face, and neighboring lanes block side exits. The row of 2s at the bottom does the same.",10.8,13.5)
    paragraph(c,227,130,347,"At the left 5, the east face is 1 and the south face is 3. Roll east to show 6, or south to show 4. Across that row the south face stays 3, so the die can cross down only where a 4 lies below.",10.8,13.5)
    paragraph(c,227,70,347,"Cross on the left to choose <i>s</i> to <i>a</i>, as drawn. Cross on the right to choose <i>s</i> to <i>t</i>. The remaining squares pair off. The next three patches must alternate sides or trap a loop.",10.8,13.5)
    c.showPage()
    c.save()


if __name__=="__main__":
    make_figure("graph-outlines",490,114,graph_figure)
    make_figure("plane-contacts",475,114,contact_panels)
    make_figure("strip-wirings",475,114,sweep_figure)
    make_figure("numbered-selector",462,106,core_figure)
    make_figure("finite-templates",475,161,tile_figure)
    explainer()
