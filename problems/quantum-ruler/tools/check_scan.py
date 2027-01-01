"""Independent decimal reconstruction for the copper-nitrate point scan.

Uses no Quantum Ruler library code. This is a cross-check of the printed
inequalities and explicit completions. Integer enclosures in scan.py and
scan_archive.py are the acceptance test. No optimization is run here.
"""
import argparse
from decimal import Decimal as D, localcontext
from hashlib import sha256
from pathlib import Path


HASH="8f531888de224cd0af202c511819fa56199b12365d4814e6ea3f8ab268ae6cb3"
PICKS=(9,11,12,13,15,17,26,28,29,31)
COEFF=(32290923,51674543,6099546,49157564,49637901,
       47013081,56953420,49969644,21044763,66903273)
FILTER=(8,11,12,15,16)
SIGNED=(-2401956518,277168805,-154689577,102270313,-105962705)
CONST=D("0.398942280401432677939946059934381868475858631")
SIG=D(".030")
H=D(".03686")
TEMP=D(".35")*D(".086174")
# Table energies and fitted areas are transcribed independently as integers.
A=[(38350,11712042830),(38375,18309168180),(42775,22050616270),
   (42800,604350530),(47725,2539377580),(47750,590678860),
   (79700,15117730),(79725,126646460),(87000,225158130),(87025,42731740)]
B=[(40075,27625554876),(40100,25376168997),(46725,1916199861),
   (46750,3321643784),(79850,163967082),(87875,303950538)]


def check(v,message):
    if not v:
        raise ArithmeticError(message)


def kernel(x,h):
    return (-(x/h)**2/2).exp()


def proof(folder):
    raw=(Path(folder)/"CopperNitrate_Swq_2pid.dat").read_bytes()
    check(sha256(raw).hexdigest()==HASH,"input digest")
    table=[tuple(map(D,r.split())) for r in raw.decode("ascii").splitlines()
           if r.strip() and not r.startswith("#")]
    check(len(table)==68 and sum(y<0 for x,y,e in table)==24,"dimensions")
    x,y,e=map(lambda col: [D(0),*col],zip(*table))
    hi=[v+3*w for v,w in zip(y,e)]
    lo=[v-3*w for v,w in zip(y,e)]
    # Geometric-mean version, independent of the slopes in the input.
    for i,j,k in ((1,3,5),(2,3,4)):
        t=(x[k]-x[j])/(x[k]-x[i])
        diff=lo[j].ln()-t*hi[i].ln()-(1-t)*hi[k].ln()
        maximum=((x[j]-x[i])*(x[k]-x[j])/(2*diff)).sqrt()
        check(maximum<D(".01671"),"low-energy conflict")
        print("Three-row width ceiling",i,j,k,format(maximum,".10f"))

    signed={i:D(v)/10**8 for i,v in zip(FILTER,SIGNED)}
    delta=sum(q*(lo[i] if q>0 else hi[i]) for i,q in signed.items())
    check(delta>D(".00211"),"independent separation")
    # Uniform mesh with different endpoints and spacing from the library.
    for i,z in ((8,D(".265")),(16,D(".565"))):
        total=sum(v*kernel(x[j]-z,H) for j,v in signed.items() if v>0)
        check(total < -signed[i]*kernel(x[i]-z,H),"tails")
    step=D(".000075")
    signed_max=max(sum(v*kernel(x[j]-D(".265")-k*step,H)
                       for j,v in signed.items()) for k in range(4001))
    upper=signed_max+sum(map(abs,signed.values()))*step**2/(8*H**2)
    check(upper<D("-.00008"),"negative kernel")
    print("Signed test",format(delta,".10f"),"interior",format(upper,".10f"))

    for radius,guard in [(D(0),D(".0003")),(D(".0015"),D(".0004"))]:
        w={i:D(j)/10**9 for i,j in zip(PICKS,COEFF)}
        score=sum(t*lo[i] for i,t in w.items())-guard*hi[7]
        # The lower energy guard works on either energy sign.
        q=sum(t*kernel(x[i]-radius-D(".08"),D(".05")) for i,t in w.items())
        check(q < guard*kernel(x[7]+radius-D(".08"),D(".05")),"guard")
        def thermal(a):
            b=(-a/TEMP).exp()
            return ((1-b)/(1+b))**2
        for low,z in ((D(".07"),D(".19")),(D(".18"),D(".31"))):
            total=D(0)
            for i,t in w.items():
                dist=x[i]-radius-z
                s=min(D(".05"),max(dist,SIG))
                total+=t*kernel(dist,s)*CONST/s
            check(total<thermal(low),"middle")
        step=D(".0002")
        peak=max(sum(t*kernel(max(0,abs(x[i]-k*step)-radius),SIG) for i,t in w.items())
                 for k in range(1600,4401))*CONST/SIG
        high=peak+step**2*CONST*sum(w.values())/(8*SIG**3)
        lower=4*score*thermal(D(".30"))/high
        check(lower*(D(".928") if radius else D(".8898"))>2,"gain")
        print("Gain sufficient at drift",radius,format(2/lower,".10f"))

    for atoms,width,gain,n in ((A,SIG,D(".8894"),2),(A,SIG,D(1),4),
                                (B,D(".03685"),D(1),4)):
        c=D(n+4)/12
        used=D(0)
        pred=[D(0)]*69
        kt=D(".30")*D(".08617333262")
        # Compute full thermal populations and folded + elastic line weights.
        for k in range(len(atoms)+1):
            w=D(3) if k==len(atoms) else D(atoms[k][0])/100000
            p=(-w/kt).exp()
            ground=1/(1+(2**n-1)*p)
            frac=1-used if k==len(atoms) else D(atoms[k][1])*gain/(10**11*ground*c)
            check(frac>0,"normalization")
            used+=frac
            for i in range(1,69):
                pos=kernel(x[i]-w,width)
                neg=kernel(x[i]+w,width)
                zero=kernel(x[i],width)
                mass=c*(pos+p*neg)+(D(2**n)/4-2*c)*p*zero
                pred[i]+=frac*ground*mass*CONST/(gain*width)
        residual=[abs(pred[i]-y[i])/e[i] for i in range(1,69)]
        check([i+1 for i,r in enumerate(residual) if r>=3]==[3],"exception")
        retained=max(r for i,r in enumerate(residual) if i!=2)
        check(retained<D("2.99916"),"rounded line system")
        print("Thermal fit",width,n,gain,format(retained,".9f"))
    print("PASS 68 point estimates, two ceilings, four-spin threshold and thermal countermodel")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive",type=Path,default=Path(__file__).resolve().parents[1]/".cache"/"copper")
    with localcontext() as ctx:
        ctx.prec=44
        proof(parser.parse_args().archive)
