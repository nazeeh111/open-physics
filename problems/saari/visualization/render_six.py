"""An orthographic view of the certified six-body trajectory."""
from itertools import combinations
import argparse
import json
from functools import lru_cache
from math import dist, fsum, sqrt
from pathlib import Path
import matplotlib
from PIL import Image, ImageDraw, ImageFont

HERE=Path(__file__).resolve().parent
FONTS=Path(matplotlib.get_data_path())/"fonts"/"ttf"
W,H,D=1080,570,2
BG,FG,DIM,GRID="#092327","#fff9ed","#aac5c5","#28484c"
MINT,GOLD="#74e4c1","#ffb775"

def dot(x,y):
    return fsum(a*b for a,b in zip(x,y))

def unit(x):
    r=sqrt(dot(x,x))
    return tuple(v/r for v in x)


# These two rows have unit length and are orthogonal. Projection uses
# the same scale for both axes and never follows an individual label.
u=unit((-.71199214526598,-.32765736179779,.62105381275640))
v=unit(( .64178603558943, .05521976610323,.76489310491983))

def screen(x):
    return (315+93*dot(u,x),312-93*dot(v,x))

def validate(data):
    assert abs(dot(u,v))<1e-13 and abs(dot(u,u)-1)+abs(dot(v,v)-1)<1e-14
    mass,rows=data["mass"],data["frames"]
    assert len(rows)==66 and data["dt"]==.1 and len(mass)==6
    assert abs(sum(mass)-1)<1e-12 and min(mass)>.1
    edges=list(combinations(range(6),2))
    for n,row in enumerate(rows):
        x,w=row["q"],row["v"]
        for vec in [x,w]:
            assert len(vec)==6 and max(abs(dot(mass,coord)) for coord in zip(*vec))<1e-11
        forecast=[(-r[0]+7*r[1]-4*r[2])/2 for r in zip(*x)]
        assert dist(forecast,row["predict"])<1e-11
        assert abs(dist(x[3],forecast)-row["error"])<1e-11
        r=[dist(x[i],x[j]) for i,j in edges]
        I=fsum(m*dot(q,q) for q,m in zip(x,mass))
        K=fsum(m*dot(z,z) for z,m in zip(w,mass))
        U=fsum(mass[i]*mass[j]/s for (i,j),s in zip(edges,r))
        assert abs(I/data["inertia"]-1-row["gain"])<1e-10
        A=[fsum(m*(q[j]*z[k]-q[k]*z[j]) for q,z,m in zip(x,w,mass))
           for j,k in ((1,2),(2,0),(0,1))]
        if not n:
            energy,am=.5*K-U,A
            assert abs(K-U)<1e-10 and dist(forecast,x[3])<1e-12
        else:
            assert abs(.5*K-U-energy)<1e-10 and dist(A,am)<1e-10
            assert rows[n-1]["gain"]<row["gain"] and rows[n-1]["error"]<row["error"]
        for a,b in map(screen,x+[forecast]):
            assert 36<a<573 and 125<b<485,(n,a,b)
        assert min(dist(screen(x[i]),screen(x[j])) for i,j in edges)>72
        assert min(dist(screen(x[i]),screen(forecast)) for i in (0,1,2,4,5))>72
    print("PASS camera, center, energy, angular momentum, prediction and both measurements")

@lru_cache(None)
def font(face,size):
    return ImageFont.truetype(str(FONTS/(face+".ttf")),size*D)

def draw(data,n):
    im=Image.new("RGB",(W*D,H*D),BG)
    pen=ImageDraw.Draw(im)
    rows=data["frames"]
    x=rows[n]["q"]
    def text(x,y,s,size=17,c=FG,face="DejaVuSans",anchor="ls"):
        f=font(face,size)
        a,b,r,h=pen.textbbox((x*D,y*D),s,font=f,anchor=anchor)
        assert min(a,b)>0 and r<W*D and h<H*D,(s,a,b,r,h)
        pen.text((x*D,y*D),s,c,font=f,anchor=anchor)
    def line(a,b,c=GRID,width=1):
        pen.line([round(z*D) for z in (*a,*b)],fill=c,width=round(width*D))
    def dot_at(p,r,c):
        a,b=p
        pen.ellipse([round(z*D) for z in (a-r,b-r,a+r,b+r)],fill=c)
    def blend(c,t):
        return tuple(round(int(BG[k:k+2],16)*(1-t)+int(c[k:k+2],16)*t) for k in (1,3,5))
    def ring(p,r,c,width=2):
        a,b=p
        pen.ellipse([round(z*D) for z in (a-r,b-r,a+r,b+r)],outline=c,width=round(width*D))
    text(36,39,"OPEN PHYSICS    /    SIX BODIES IN THREE DIMENSIONS",14,MINT,"DejaVuSans-Bold")
    text(36,85,"When does body 4 leave its predicted path?",36,FG,"STIXGeneral")
    text(1044,69,f"t = {n/10:4.1f}",26,FG,"DejaVuSansMono","rs")
    line((36,103),(1044,103))
    line((592,128),(592,472))
    colors=[MINT]*3+[GOLD,"#a5b6cc","#a5b6cc"]
    for i in range(6):
        for j in range(max(0,n-26),n):
            line(screen(rows[j]["q"][i]),screen(rows[j+1]["q"][i]),
                 blend(colors[i],.72*(j-n+27)/27),3.2 if i==3 else 2.2)
    pts=list(map(screen,x))
    for i,j in ((0,1),(0,2),(1,2)):
        line(pts[i],pts[j],blend(MINT,.48),1.5)
    q=screen(rows[n]["predict"])
    line(pts[3],q,GOLD,2.2)
    ring(q,24,BG,4)
    ring(q,24,FG,2)
    for i,p in enumerate(pts):
        rad=16 if i==3 else 14
        dot_at(p,rad+2.2,BG)
        dot_at(p,rad,colors[i])
        text(p[0],p[1]+1,str(i+1),16,BG,"DejaVuSans-Bold","mm")
    for y,title,order,values,hi,valuestr,color in [
        (145,"Prediction error",4,[r["error"] for r in rows],1.,
         f"{rows[n]['error']:.6f}",GOLD),
        (335,"Inertia change",6,[r["gain"]*100 for r in rows],1.,
         f"{rows[n]['gain']*100:.5f}%",MINT)]:
        text(628,y,title,21,FG,"DejaVuSans-Bold")
        text(1044,y,valuestr,23,color,"DejaVuSansMono","rs")
        text(628,y+27,f"First change at order {order}",15,DIM)
        left,right=681,1036
        low,high=y+134,y+49
        def point(j):
            return (left+j*(right-left)/65,low-values[j]*(low-high)/hi)
        for level,height in [(0,low),(hi,high)]:
            line((left,height),(right,height))
            suffix="%" if order==6 else ""
            text(left-13,height+5,f"{level:g}"+suffix,14,DIM,"DejaVuSansMono","rs")
        for j in (0,20,40,65):
            xx=point(j)[0]
            line((xx,low),(xx,high),blend(DIM,.16))
            if order==6:text(xx,low+23,f"{j/10:g}",14,DIM,"DejaVuSansMono","ms")
        for j in range(65):
            line(point(j),point(j+1),color if j<n else blend(color,.28),2.8 if j<n else 1.7)
        xx,yy=point(n)
        line((xx,high),(xx,low),blend(color,.58))
        dot_at((xx,yy),6.5,BG)
        dot_at((xx,yy),4.5,color)
    line((36,509),(1044,509))
    ring((48,539),9,FG)
    text(72,545,"Prediction from bodies 1, 2 and 3",16,FG)
    dot_at((396,539),8,GOLD)
    text(416,545,"Actual body 4",16,GOLD)
    text(1044,545,"Fixed camera   /   Errors measured in 3D",16,DIM,"DejaVuSans","rs")
    return im.resize((W,H),Image.Resampling.LANCZOS)

def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check",action="store_true")
    ap.add_argument("--sample",type=Path)
    ap.add_argument("--index",type=int,default=63)
    args=ap.parse_args()
    data=json.loads((HERE/"six.json").read_text())
    validate(data)
    if args.sample:
        draw(data,args.index).save(args.sample)
        return
    dest=HERE/"six.gif"
    duration=[1000]+[100]*64+[2000]
    def frame(i):
        return draw(data,i).quantize(128,method=Image.Quantize.MEDIANCUT,dither=Image.Dither.NONE)
    if not args.check:
        frames=[frame(i) for i in range(66)]
        frames[0].save(dest,save_all=True,append_images=frames[1:],loop=0,
                       duration=duration,disposal=1,optimize=False)
    with Image.open(dest) as gif:
        assert gif.size==(W,H) and gif.n_frames==66 and gif.info["loop"]==0
        for i in range(66):
            gif.seek(i)
            assert gif.info["duration"]==duration[i]
            assert gif.convert("RGB").tobytes()==frame(i).convert("RGB").tobytes(),i
    print("PASS all 66 rendered frames and durations")

if __name__=="__main__":
    main()
