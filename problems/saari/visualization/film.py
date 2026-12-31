#!/usr/bin/env python3
"""Draw a silent comparison from physical space. No image or audio inputs."""
import argparse
import json
import math
from functools import lru_cache
from pathlib import Path
import subprocess
import shutil

import matplotlib
from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parent
FONTS = Path(matplotlib.get_data_path()) / "fonts/ttf"
data = json.loads((ROOT/"index.html").read_text().split("const data=",1)[1].split(";\n",1)[0])
frames = data["frames"]
assert len(frames)==81 and data["dt"]==.025
D = 2
W,H = 1280,720
paper,ink,green,muted,line = "#F7F6F0","#102E30","#00665E","#486468","#C3D2CB"
navy,petrol,slate = "#0C272D","#143A40","#B0C8C8"
hot,orange = "#A04522","#FFB365"
palette = ["#FFB463","#70E0C1","#BEADFF","#9ECFFF"]
angles = [.4,.43]


@lru_cache(None)
def font(face, size):
    src={"serif":"STIXGeneral","bold":"DejaVuSans-Bold","sans":"DejaVuSans",
         "mono":"DejaVuSansMono","italic":"STIXGeneralItalic"}[face]
    return ImageFont.truetype(str(FONTS/(src+".ttf")),round(size*D))


def text(x,y,s,face="sans",size=16,c=ink,anchor="ls"):
    dr.text((x*D,y*D),s,font=font(face,size),fill=c,anchor=anchor)


def seg(a,b,col,sw=1):
    dr.line([tuple(z*D for z in p[:2]) for p in [a,b]],fill=col,width=max(1,round(sw*D)))


def circ(x,y,r,c):
    dr.ellipse([(x-r)*D,(y-r)*D,(x+r)*D,(y+r)*D],fill=c)


def rect(x,y,w,h,fill,r=0):
    dr.rounded_rectangle((D*x,D*y,D*(x+w),D*(y+h)),radius=D*r,fill=fill)


def dotted(a,b,c):
    n=max(1,int(math.dist(a[:2],b[:2])/9))
    lerp=lambda s: [x+(y-x)*s/n for x,y in zip(a,b)]
    for k in range(n):
        seg(lerp(k),lerp(k+.52),c,.85)


def project(p):
    co,si=math.cos(angles[0]),math.sin(angles[0])
    ct,st=math.cos(angles[1]),math.sin(angles[1])
    x,y,z=p
    return x*co+y*si, z*ct-(-x*si+y*co)*st,z*st+(-x*si+y*co)*ct


projected=[[project(q) for q in f["q"]] for f in frames]
allq=sum(projected,[])
cx,cy=[(min(v)+max(v))/2 for v in list(zip(*allq))[:2]]
r=69
proj=lambda p:(406+(p[0]-cx)*r,331-(p[1]-cy)*r,p[2])
scene=[[proj(p) for p in q] for q in projected]
lengths=[math.dist(f["q"][0],f["q"][2]) for f in frames]
drifts=[f["delta"]*1e9 for f in frames]


def chart(i,a,y,lo,hi,c):
    point=lambda j:(853+357*j/80,y+91-91*(a[j]-lo)/(hi-lo))
    for j in range(3):
        ty=y+91-j*45.5
        seg((853,ty),(1210,ty),line)
        text(841,ty+4,"%g"%(lo+(hi-lo)*j/2),"mono",12,muted,"rs")
        text(853+178.5*j,y+110,str(j),"mono",12,muted,"ms")
    for j in range(80):
        seg(point(j),point(j+1),c if j<i else "#A5B5B0",2.5)
    x,b=point(i)
    seg((x,y-4),(x,y+93),c,.9)
    circ(x,b,6,paper)
    circ(x,b,4.5,c)


def draw(i):
    global dr
    im=Image.new("RGB",(W*D,H*D),paper)
    dr=ImageDraw.Draw(im)
    text(48,41,"OPEN PHYSICS    /    NEWTONIAN DYNAMICS","bold",13,green)
    text(46,96,"How much can a shape change?","serif",49)
    text(1227,43,"FOUR BODIES    /    G = 1","mono",14,muted,"rs")
    text(1227,92,"t = %5.3f"%(i/40),"mono",28,ink,"rs")
    seg((48,116),(1230,116),line)
    rect(48,139,715,385,navy,12)
    text(69,166,"SPATIAL MOTION","bold",13,slate)
    text(739,166,"Orthographic view","sans",13,slate,"rs")
    for j in range(-4,5):
        for k in range(2):
            def grid(a):
                p=[j,a] if k else [a,j]
                return proj(project([p[0]-1.4,p[1]-.9,0]))
            a,b=grid(-3),grid(3)
            # Clip grid segments at the fixed field rectangle.
            low,high=0,1
            for dim,l,h in [(0,50,761),(1,182,482)]:
                v=b[dim]-a[dim]
                if abs(v)<1e-12: continue
                z,t=sorted(((l-a[dim])/v,(h-a[dim])/v))
                low,high=max(low,z),min(high,t)
            if low<high:
                lerp=lambda t:[x+(y-x)*t for x,y in zip(a,b)]
                seg(lerp(low),lerp(high),petrol,.8)
    q=scene[i]
    for a in range(4):
        for k in range(80):
            if k<i:
                seg(scene[k][a],scene[k+1][a],palette[a],1.7)
            elif k%3!=2:
                seg(scene[k][a],scene[k+1][a],"#668789",1.2)
        for b in range(a): dotted(q[a],q[b],"#567879")
    seg(q[0],q[2],orange,2.2)
    x,y,_=proj((0,0,0))
    circ(x,y,5,slate);circ(x,y,4,navy)
    seg((x-7,y),(x+7,y),slate);seg((x,y-7),(x,y+7),slate)
    for a in sorted(range(4),key=lambda j:q[j][2]):
        x,y,_=q[a]
        if a in [0,2]:
            circ(x,y,14,orange);circ(x,y,13,navy)
        circ(x,y,9.1,palette[a]);circ(x-2,y-2,3.2,"#FFFCF1")
        dx,dy=[(-24,-2),(-24,15),(16,-10),(16,7)][a]
        text(x+dx,y+dy,str(a+1),"bold",15,palette[a])
    for a,ma in enumerate(data["mass"]):
        cx0=76+a*146
        circ(cx0,499,5,palette[a])
        text(cx0+12,504,"%s · %.3f"%(a+1,ma),"mono",14,"#DBE9E6")
    text(742,504,"Body · mass","sans",13,slate,"rs")
    text(806,160,"01   PAIR DISTANCE  1–3","bold",13,hot)
    text(805,204,"%.5f"%lengths[i],"serif",40)
    text(1228,199,"%+.2f%%"%(100*(lengths[i]/lengths[0]-1)),"mono",19,hot,"rs")
    chart(i,lengths,225,2.9,3.4,hot)
    text(806,373,"02   CHANGE IN INERTIA","bold",13,green)
    if i:
        a,b=("%.4e"%frames[i]["delta"]).split('e')
        text(805,417,a+" × 10","serif",37)
        text(993,400,"−"+str(-int(b)),"serif",22)
    else:
        text(805,417,"0","serif",37)
    text(1229,412,"Axis in billionths","sans",14,muted,"rs")
    chart(i,drifts,436,0,1.2,green)
    seg((48,559),(763,559),line)
    text(48,615,"The twentieth derivative","serif",35)
    text(48,651,"The first 19 derivatives of inertia vanish at zero. The separation still changes.","sans",17,muted)
    text(48,680,"The increase is positive at every later time shown. The change rules out constant inertia.","sans",16,muted)
    rect(915,598,311,7,"#D6E0DA",3)
    if i:
        rect(915,598,311*i/80,7,green,3)
    circ(915+311*i/80,601.5,6.5,green)
    text(915,635,"0","mono",13,muted);text(1226,635,"2","mono",13,muted,"rs")
    text(1226,681,"81 verified times   /   t = 0 to 2","mono",14,green,"rs")
    return im.resize((W,H),Image.Resampling.LANCZOS)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--frame",type=int,choices=range(81))
    ap.add_argument("--out",type=Path)
    opt=ap.parse_args()
    if opt.frame is not None:
        draw(opt.frame).save(opt.out)
        return
    command = ["ffmpeg"] if shutil.which("ffmpeg") else ["stackplus-media","ffmpeg"]
    out=opt.out or ROOT / "four-bodies.mp4"
    command+=["-hide_banner","-v","error","-f","rawvideo","-pix_fmt","rgb24","-s","1280x720",
              "-r","10","-i","-","-an","-c:v","libx264","-pix_fmt","yuv420p","-crf","16",
              "-movflags","+faststart","-y",str(out)]
    with subprocess.Popen(command,stdin=subprocess.PIPE) as ff:
        for i in range(81):
            pixels=draw(i).tobytes()
            count=16 if i==0 else 26 if i==80 else 1
            for _ in range(count):
                ff.stdin.write(pixels)
        ff.stdin.close()
        if ff.wait():
            raise RuntimeError("Video generation failed")


if __name__=="__main__":
    main()
