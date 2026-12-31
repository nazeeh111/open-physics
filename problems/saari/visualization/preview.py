"""GitHub preview derived from the same certified, centered data as the film."""
import argparse
from itertools import combinations
from math import dist
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont
from film import frames, projected, cx, cy, FONTS, palette

HERE=Path(__file__).resolve().parent
WIDTH,HEIGHT=1024,410
D=2
navy="#0A2429"
low="#19383D"
pale="#B6CAC9"
bright="#F7F6EF"
orange="#FFB667"
mint="#6CE7C0"
length=[dist(f['q'][0],f['q'][2]) for f in frames]
drift=[f['delta'] for f in frames]
assert all(a>b for a,b in zip(length,length[1:]))
assert all(a<b for a,b in zip(drift,drift[1:]))
assert .120 < 1-length[-1]/length[0] < .121
assert 1.12208e-9 < drift[-1] < 1.12210e-9

def render(n):
    im=Image.new('RGB',(WIDTH*D,HEIGHT*D),navy)
    draw=ImageDraw.Draw(im)
    def txt(x,y,content,size,face="sans",ink=bright,anchor="ls"):
        family={"serif":"STIXGeneral","bold":"DejaVuSans-Bold",
                "mono":"DejaVuSansMono","sans":"DejaVuSans"}[face]
        font=ImageFont.truetype(str(FONTS/(family+".ttf")),D*size)
        box=draw.textbbox((x*D,y*D),content,font=font,anchor=anchor)
        assert box[0]>=0 and box[2]<WIDTH*D and 0<=box[1]<box[3]<HEIGHT*D,box
        draw.text((x*D,y*D),content,font=font,fill=ink,anchor=anchor)
    def line(a,b,color,width=1):
        draw.line(tuple(round(D*v)for v in (*a[:2],*b[:2])),color,round(width*D))
    def dot(x,y,r,color):
        draw.ellipse(tuple(round(D*v)for v in (x-r,y-r,x+r,y+r)),fill=color)
    def pos(v):
        return 304+(v[0]-cx)*60,219-(v[1]-cy)*60,v[2]
    def chart(y,series,hi,lo,color):
        def point(k):
            return 642+340*k/80,y+60*(1-(series[k]-lo)/(hi-lo))
        for j in (0,30,60):line((642,y+j),(982,y+j),low)
        for j in range(80):line(point(j),point(j+1),color if j<n else "#49646A",3)
        x,z=point(n)
        line((x,y-2),(x,y+63),color,1.5)
        dot(x,z,8,navy)
        dot(x,z,6,color)
    txt(36,49,"A changing tetrahedron",36,"serif")
    txt(564,48,"t = %.2f"%(n/40),21,"mono",pale,"rs")
    line((36,69),(567,69),"#315459")
    line((601,31),(601,379),"#315459")
    # The camera and scale remain fixed. Dots ahead of a body mark later samples.
    for j in range(4):
        for k in range(0,80):
            a=pos(projected[k][j])
            if k<n:line(a,pos(projected[k+1][j]),palette[j],2.5)
            elif k%3==0:dot(*a[:2],1.4,"#71888A")
    points=[pos(v)for v in projected[n]]
    for i,j in combinations(range(4),2):
        line(points[i],points[j],"#557276",1.4)
    line(points[0],points[2],orange,3.6)
    x,y,_=pos((0,0,0))
    dot(x,y,6,pale);dot(x,y,4.5,navy)
    line((x-9,y),(x+9,y),pale,1.2);line((x,y-9),(x,y+9),pale,1.2)
    for j in sorted(range(4),key=lambda j:points[j][2]):
        x,y,_=points[j]
        assert 42<x<569 and 85<y<347,(n,j,x,y)
        if j in (0,2):dot(x,y,15,orange);dot(x,y,13,navy)
        dot(x,y,9,palette[j]);dot(x-2,y-2,3,bright)
        dx,dy=((-30,2),(-29,19),(17,-9),(17,7))[j]
        txt(x+dx,y+dy,str(j+1),18,'bold',palette[j])
    txt(37,385,"Fixed camera   /   Center of mass marked by a cross",16,"sans",pale)
    txt(640,47,"DISTANCE  1 – 3",17,"bold",orange)
    txt(640,96,"%.5f"%length[n],42,"serif")
    txt(983,91,"%+.2f%%"%(100*(length[n]/length[0]-1)),20,"mono",orange,"rs")
    chart(113,length,3.4,2.9,orange)
    txt(640,234,"CHANGE IN INERTIA",17,"bold",mint)
    if n==0:
        txt(640,284,"0",41,"serif")
    else:
        m,e=("%.3e"%drift[n]).split("e")
        txt(640,284,m+" × 10",41,"serif")
        txt(816,263,"−"+str(-int(e)),24,"serif")
    chart(299,drift,1.2e-9,0,mint)
    txt(641,385,"0",16,'mono',pale)
    txt(812,385,"time",16,'mono',pale,'ms')
    txt(983,385,"2",16,'mono',pale,'rs')
    return im.resize((WIDTH,HEIGHT),Image.Resampling.LANCZOS)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action="store_true")
    parser.add_argument('--preview',type=Path,help='Write an endpoint PNG only')
    args=parser.parse_args()
    if args.preview:
        render(80).save(args.preview)
        return
    dest=HERE/"tetrahedron.gif"
    samples=range(0,81,2)
    def get(n):
        return render(n).quantize(128,method=Image.Quantize.MEDIANCUT,
                                  dither=Image.Dither.NONE)
    times=[1200]+[120]*39+[2200]
    if not args.check:
        images=[get(n) for n in samples]
        images[0].save(dest,save_all=True,append_images=images[1:],
                       duration=times,loop=0,optimize=False,disposal=1)
    with Image.open(dest) as im:
        assert im.n_frames==len(samples) and im.size==(WIDTH,HEIGHT)
        assert im.info['loop']==0
        for idx,n in enumerate(samples):
            im.seek(idx)
            assert im.info["duration"]==times[idx]
            assert im.convert('RGB').tobytes()==get(n).convert('RGB').tobytes(),idx
    print("41 frames replayed, all RGB pixels and durations agree", dest.stat().st_size)


if __name__=="__main__":
    main()
