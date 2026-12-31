#!/usr/bin/env python3
"""Typeset the paper and its diagrams from local data. No TeX installation required."""
import os
os.environ.setdefault("MPL_IGNORE_SYSTEM_FONTS", "1")
os.environ.setdefault("MPLBACKEND", "Agg")
from functools import lru_cache
import json
import math
from pathlib import Path
import re
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import matplotlib as mpl
from matplotlib.mathtext import MathTextParser
from matplotlib.font_manager import FontProperties

HERE = Path(__file__).resolve().parent
FONTS = Path(mpl.get_data_path()) / "fonts/ttf"
DATA = json.loads((HERE.parent/"visualization/index.html").read_text().split("const data=",1)[1].split(";\n",1)[0])
mpl.rcParams["mathtext.fontset"] = "stix"
parser = MathTextParser("path")
W, H = 612, 792
left, width = 65, 482
ink, green, muted, thin, rust = "#132E32", "#006963", "#415F62", "#BBD0CB", "#A24120"
fonts = {}
for family, file in {"body":"STIXGeneral", "bold":"STIXGeneralBol",
                     "ital":"STIXGeneralItalic","sans":"DejaVuSans","label":"DejaVuSans-Bold",
                     "mono":"DejaVuSansMono"}.items():
    pdfmetrics.registerFont(TTFont(family, str(FONTS/(file+".ttf"))))
    fonts[file+".ttf"]=family

@lru_cache(None)
def math_shape(s,size):
    return parser.parse("$"+s+"$",72,prop=FontProperties(size=size))

def color(c):
    cv.setFillColor(HexColor(c))

def put(x,y,s,face="body",size=12.1,c=ink,align="left"):
    color(c)
    cv.setFont(face,size)
    {"left":cv.drawString,"right":cv.drawRightString,"center":cv.drawCentredString}[align](x,y,s)

def rule(x,y,x2,y2,stroke=thin,sw=.65):
    cv.setStrokeColor(HexColor(stroke))
    cv.setLineWidth(sw)
    cv.line(x,y,x2,y2)

def dot(x,y,r,c):
    color(c)
    cv.circle(x,y,r,stroke=0,fill=1)

def formula(x,y,s,size,c):
    _,_,_,gs,rects = math_shape(s,size)
    for ft,z,code,*_,u,v in gs:
        name = Path(ft.fname).name
        if name not in fonts:
            pdfmetrics.registerFont(TTFont(name,ft.fname))
            fonts[name]=name
        font=fonts[name]
        if code not in pdfmetrics.getFont(font).face.charWidths:
            raise ValueError((s,code,chr(code),font))
        put(x+float(u),y+float(v),chr(code),font,float(z),c)
    color(c)
    for u,v,w,h in rects:
        cv.rect(x+float(u),y+float(v),float(w),float(h),stroke=0,fill=1)

def tokens(s, size, face):
    out = []
    for chunk in re.split(r"(\$[^$]*\$|\*\*[^*]+\*\*|\[[^\]]+\]\([^)]+\))",s):
        if not chunk:
            continue
        if chunk.startswith("$"):
            m=chunk[1:-1]
            w,h,d,_,_=math_shape(m,size)
            out.append(("math",m,float(w),float(h-d),float(d)))
        elif chunk.startswith("[") and "](" in chunk:
            label,url=chunk[1:-1].split("](")
            out.append(("link",(label,url),pdfmetrics.stringWidth(label,face,size),0,0))
        else:
            f="bold" if chunk.startswith("**") else face
            for word in re.findall(r"\s+|\S+",chunk.strip("*")):
                if word.isspace():
                    out.append(None)
                else:
                    out.append((f,word,pdfmetrics.stringWidth(word,f,size),0,0))
    groups=[]
    for item in out:
        if item is None:
            if groups and groups[-1]:
                groups.append([])
        else:
            if not groups:
                groups.append([])
            groups[-1].append(item)
    return [q for q in groups if q]

def paragraph(s,y,size=12.1,face="body",c=ink,x=left,w=width,lead=16.2,after=9):
    groups=tokens(s,size,face)
    gap=size*.261
    used=0
    line=[]
    lines=[]
    for group in groups:
        gw=sum(z[2] for z in group)
        if gw>w+.01:
            raise ValueError(f"word too wide {gw}: {group}")
        if line and used+gap+gw>w:
            lines.append((line,used))
            used=0
            line=[]
        used+=gw+(gap if line else 0)
        line.append(group)
    if line:
        lines.append((line,used))
    for i,(line,used) in enumerate(lines):
        pen=x
        above=max(t[3] for g in line for t in g)
        below=max(t[4] for g in line for t in g)
        y-=max(0,above-.89*size)
        space=gap
        if i!=len(lines)-1 and len(line)>2:
            space+=min(.4*gap,(w-used)/(len(line)-1))
        for group in line:
            for kind,data,gw,_,_ in group:
                if kind=="math":
                    formula(pen,y,data,size,c)
                elif kind=="link":
                    lab,url=data
                    put(pen,y,lab,face,size,green)
                    cv.linkURL(url,(pen,y-2,pen+gw,y+size),relative=0,thickness=0)
                    rule(pen,y-1.7,pen+gw,y-1.7,green,.35)
                else:
                    put(pen,y,data,kind,size,c)
                pen+=gw
            pen+=space
        y-=lead+max(0,below-.3*size)
    return y-after

def equation(s,y):
    fs=13
    w,h,d,_,_=math_shape(s,fs)
    while w>width-8 and fs>11.1:
        fs-=.25
        w,h,d,_,_=math_shape(s,fs)
    if w>width-7:
        raise ValueError(("display too wide",s,w))
    y-=max(0,h-d-10)
    formula(left+(width-w)/2,y,s,fs,ink)
    return y-max(22,17+d)

def header(no,title,tag):
    put(left,H-39,"OPEN PHYSICS    /    NEWTONIAN DYNAMICS","label",8.2,green)
    put(W-left,H-39,tag.upper(),"mono",8.3,muted,"right")
    rule(left,H-51,W-left,H-51)
    put(left,35,"Constant inertia in space","ital",10,muted)
    put(W-left,35,str(no).zfill(2),"mono",9,green,"right")
    rule(left,49,W-left,49)
    cv.bookmarkPage("s"+str(no))
    cv.addOutlineEntry(title,"s"+str(no),0)
    fs=27
    while pdfmetrics.stringWidth(title,"body",fs)>width:
        fs-=.5
    put(left,H-89,title,"body",fs,ink)
    return H-119

def trajectory(y):
    f=DATA["frames"]
    # Orthographic projection onto a fixed pair of orthogonal unit axes.
    def project(p):
        a,t=.4,.43
        co,si=math.cos(a),math.sin(a)
        x,b,z=p
        return (x*co+b*si, z*math.cos(t)-(-x*si+b*co)*math.sin(t))
    pts=[[project(p) for p in frame["q"]] for frame in f]
    allpts=[p for frame in pts for p in frame]
    cx,cy=[(min(v)+max(v))*.5 for v in zip(*allpts)]
    for n,i in enumerate((0,40,80)):
        ox=left+77+164*n
        def tr(p):
            a,b=p
            return ox+(a-cx)*16.9,y-46+(b-cy)*16.9
        q=[tr(p) for p in pts[i]]
        if n:
            rule(ox-82,y-94,ox-82,y+5)
        for j in range(4):
            for k in range(j):
                rule(*q[j],*q[k],thin,.75)
            for k in range(0,i):
                rule(*tr(pts[k][j]),*tr(pts[k+1][j]),green,1.05)
        rule(*q[0],*q[2],rust,1.5)
        for j,(x,b) in enumerate(q):
            dot(x,b,3,rust if j in (0,2) else ink)
            put(x+4,b+(3 if j!=1 else -7),str(j+1),"label",7.4,ink)
        a,b=tr((0,0))
        rule(a-3,b,a+3,b,muted)
        rule(a,b-3,a,b+3,muted)
        put(ox,y-99,"t = "+str(n),"mono",8.6,muted,"center")
    return y-121

def charts(y):
    frames=DATA["frames"]
    records=[math.dist(f["q"][0],f["q"][2]) for f in frames]
    drift=[f["delta"]*1e9 for f in frames]
    for j,(a,name,c,lo,hi) in enumerate(((records,"Distance between 1 and 3",rust,2.9,3.4),
                                        (drift,"Change in inertia in billionths",green,0,1.2))):
        x0=left+j*250+29
        put(x0-29,y,name,"label",9.1,c)
        for tick in range(3):
            v=lo+(hi-lo)*tick/2
            r=y-102+tick*39
            rule(x0,r,x0+194,r,thin,.55)
            put(x0-5,r-2,"%g"%v,"mono",7.8,muted,"right")
            put(x0+tick*97,y-115,str(tick),"mono",8,muted,"center")
        def pt(k):
            return x0+194*k/80,y-102+78*(a[k]-lo)/(hi-lo)
        for i in range(80):
            rule(*pt(i),*pt(i+1),c,1.65)
        for i in range(0,81,20):
            dot(*pt(i),2.25,c)
    return y-138

def graphs(y):
    # Every unlabeled graph on four vertices with two, three, four or five edges.
    patterns=[
        ("Adjacent", "01 12"), ("Matching","01 23"), ("Path","01 12 23"),
        ("Triangle","01 12 20"), ("Star","01 02 03"),
        ("Cycle","01 12 23 30"), ("Five","01 12 23 30 02"),
    ]
    for idx,(name,edges) in enumerate(patterns):
        ox=left+width*(idx+.5)/7
        if idx:
            rule(ox-width/14,y-64,ox-width/14,y+1,thin,.5)
        points=[(ox+dx,y-22+dy) for dx,dy in [(-16,16),(16,16),(16,-16),(-16,-16)]]
        for edge in edges.split():
            a,b=map(int,edge)
            rule(*points[a],*points[b],rust,2.05)
        for point in points:
            dot(*point,3.4,ink)
        put(ox,y-60,name,"label",8,muted,"center")
    return y-83

def render():
    global cv
    out=HERE/"inertia.pdf"
    cv=Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
    cv.setCreator("Open Physics • ReportLab and Matplotlib")
    cv.setTitle("Constant inertia in space | Saari’s conjecture and the spatial four-body problem")
    cv.setSubject("Proposed four-body proof, a guide to the verification and open problems for five or more bodies")
    cv.setAuthor("Open Physics research notes")
    pages=(HERE/"inertia.md").read_text().strip().split("\n---\n")
    end=[]
    for no,page in enumerate(pages,1):
        groups=page.strip().split("\n\n")
        title,tag=groups.pop(0).removeprefix("# ").split(" | ")
        y=header(no,title,tag)
        for part in groups:
            part=part.strip()
            if not part: continue
            if part.startswith("## "):
                y-=5
                put(left,y,part[3:],"bold",14.5,green)
                y-=21
            elif part.startswith("$$"):
                y=equation(part.strip("$").strip(),y)
            elif part.startswith("> "):
                y=paragraph(part[2:],y,size=13.4,face="body",c=green,lead=18,after=12)
            elif part.startswith("!trajectory"):
                y=trajectory(y)
            elif part.startswith("!graphs"):
                y=graphs(y)
            elif part.startswith("!charts"):
                y=charts(y)
            elif part.startswith("! "):
                y=paragraph(part[2:],y,size=9.8,face="sans",c=muted,lead=14,after=10)
            else:
                y=paragraph(part,y)
        print(f"{no:2}   {round(y):4}   {title}")
        end.append(y)
        cv.showPage()
    if min(end)<39:
        print("Text overran the footer budget", flush=True)
        if not os.getenv("PROOF_LAYOUT"):
            raise RuntimeError("Check the text blocks")
    cv.save()


if __name__=="__main__":
    render()
