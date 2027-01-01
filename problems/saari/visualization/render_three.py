"""An orthographic view of the certified three-body trajectory."""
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

u=unit((-.72720918,.18143817,.66200226))
v0=(-.64125026,-.5236323,-.56089867)
v=unit(tuple(a-b*dot(u,v0) for a,b in zip(v0,u)))

def screen(x):
    return (291+114*dot(u,x),288-114*dot(v,x))

def validate(data):
    assert abs(dot(u,v))<1e-14 and abs(dot(u,u)-1)+abs(dot(v,v)-1)<1e-14
    mass,rows=data["mass"],data["frames"]
    assert len(rows)==81 and data["dt"]==.05
    assert max(abs(m-a/13849) for m,a in zip(mass,(94068,16464,32928)))<1e-13
    p=[(0,1),(0,2),(1,2)]
    for n,row in enumerate(rows):
        x,w=row["q"],row["v"]
        for vec in [x,w]:
            assert max(abs(dot(mass,coord)) for coord in zip(*vec))<1e-11
        r=[dist(x[i],x[j]) for i,j in p]
        assert all(abs(a-b)<1e-11 for a,b in zip(r,row["lengths"]))
        I=sum(m*dot(q,q) for q,m in zip(x,mass))
        K=sum(m*dot(z,z) for z,m in zip(w,mass))
        U=sum(mass[i]*mass[j]/s for (i,j),s in zip(p,r))
        assert abs(I-data["inertia"]-row["gain"])<1e-10
        A=[sum(m*(q[j]*z[k]-q[k]*z[j]) for q,z,m in zip(x,w,mass)) for j,k in p]
        if not n:
            energy,am=.5*K-U,A
            assert abs(K-U)<1e-10 and max(abs(a-b) for a,b in zip(r,[2,6,7]))<1e-11
        else:
            assert abs(.5*K-U-energy)<1e-10 and dist(A,am)<1e-10
            assert rows[n-1]["gain"]<row["gain"] and rows[n-1]["lengths"][2]>r[2]
        for a,b in map(screen,x):
            assert 37<a<584 and 107<b<476
        assert min(dist(screen(x[i]),screen(x[j])) for i,j in p)>78
    print("PASS fixed orthographic camera, center, energy, momentum and measured curves")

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
    text(36,39,"OPEN PHYSICS    /    NEWTONIAN GRAVITY",14,MINT,"DejaVuSans-Bold")
    text(36,85,"How long can a shape look still?",37,FG,"STIXGeneral")
    text(1044,68,f"t = {n/20:4.2f}",26,FG,"DejaVuSansMono","rs")
    line((36,103),(1044,103))
    line((592,128),(592,472))
    for i in range(3):
        for j in range(max(0,n-26),n):
            line(screen(rows[j]["q"][i]),screen(rows[j+1]["q"][i]),
                 blend(MINT if i==0 else GOLD,.74*(j-n+27)/27),2.6)
    pts=list(map(screen,x))
    for i,j in ((0,1),(0,2),(1,2)):
        line(pts[i],pts[j],GOLD if i==1 else "#749495",3.5 if i==1 else 1.7)
    cx,cy=screen((0,0,0))
    for width,color in [(5,BG),(1.8,DIM)]:
        line((cx-7,cy),(cx+7,cy),color,width)
        line((cx,cy-7),(cx,cy+7),color,width)
    for i,p in enumerate(pts):
        c=MINT if i==0 else GOLD
        rad=(19,14,16)[i]
        dot_at(p,rad+3,BG)
        dot_at(p,rad,c)
        text(p[0],p[1]+1,str(i+1),16,BG,"DejaVuSans-Bold","mm")

    for y,title,order,values,lo,hi,valuestr,color in [
        (145,"Side 2–3",4,[r["lengths"][2] for r in rows],4.8,7.0,
         f"{rows[n]['lengths'][2]:.5f}",GOLD),
        (335,"Inertia change",8,[r["gain"] for r in rows],0.,.16,
         f"{rows[n]['gain']:.6f}",MINT)]:
        text(628,y,title,21,FG,"DejaVuSans-Bold")
        text(1044,y,valuestr,23,color,"DejaVuSansMono","rs")
        text(628,y+27,f"First change at order {order}",15,DIM)
        left,right=681,1040
        low,high=y+134,y+49
        def point(j):
            return (left+j*(right-left)/80,low-(values[j]-lo)*(low-high)/(hi-lo))
        for level,height in [(lo,low),(hi,high)]:
            line((left,height),(right,height))
            text(left-13,height+5,f"{level:g}",14,DIM,"DejaVuSansMono","rs")
        for j in range(5):
            xx=left+j*(right-left)/4
            line((xx,low),(xx,high),blend(DIM,.16))
            if order==8:text(xx,low+23,str(j),14,DIM,"DejaVuSansMono","ms")
        for j in range(80):
            line(point(j),point(j+1),color if j<n else blend(color,.28),2.8 if j<n else 1.7)
        xx,yy=point(n)
        line((xx,high),(xx,low),blend(color,.58))
        dot_at((xx,yy),6.5,BG)
        dot_at((xx,yy),4.5,color)
    line((36,509),(1044,509))
    text(36,545,"Fixed camera   /   + center of mass   /   All distances measured in 3D",16,DIM)
    text(1044,545,"81 VERIFIED STATES",15,FG,"DejaVuSans-Bold","rs")
    return im.resize((W,H),Image.Resampling.LANCZOS)

def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check",action="store_true")
    ap.add_argument("--sample",type=Path)
    ap.add_argument("--index",type=int,default=45)
    args=ap.parse_args()
    data=json.loads((HERE/"three.json").read_text())
    validate(data)
    if args.sample:
        draw(data,args.index).save(args.sample)
        return
    dest=HERE/"three.gif"
    duration=[1100]+[80]*79+[1500]
    def frame(i):
        return draw(data,i).quantize(128,method=Image.Quantize.MEDIANCUT,dither=Image.Dither.NONE)
    if not args.check:
        frames=[frame(i) for i in range(81)]
        frames[0].save(dest,save_all=True,append_images=frames[1:],loop=0,
                       duration=duration,disposal=1,optimize=False)
    with Image.open(dest) as gif:
        assert gif.size==(W,H) and gif.n_frames==81 and gif.info["loop"]==0
        for i in range(81):
            gif.seek(i)
            assert gif.info["duration"]==duration[i]
            assert gif.convert("RGB").tobytes()==frame(i).convert("RGB").tobytes(),i
    print("PASS all 81 rendered frames and durations")

if __name__=="__main__":
    main()
