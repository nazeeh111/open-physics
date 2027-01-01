"""Typeset the measurement guide. Optional dependency ReportLab 4."""
import argparse
from fractions import Fraction as Q
from math import sqrt
from pathlib import Path
import os
from datetime import datetime, timezone
import json

from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

from quantum_ruler import __version__
from quantum_ruler.geometry import down,up

ROOT = Path(__file__).resolve().parents[1]
R = json.loads((ROOT/'reports/atlas.json').read_text())
PL = json.loads((ROOT/'reports/experiment.json').read_text())
S = R['sources']
D = R['dimpy']
B = R['bpcb']
A = R['archive']
P = R['cftd']
GH = 'https://github.com/nazeeh111/quantum-ruler'
BASE = GH+'/blob/v'+__version__+'/'
W,H = 612,792
L,RX = 46,566
FULL = RX-L
REG, BOLD = 'PublicSans','PublicSansSemibold'
INK='#151515'
BODY='#232323'
GRAY='#494949'
BLUE='#050505'
COPPER='#5b5b5b'
SEA='#404040'
GRID='#d1d1d1'
LIGHT='#f3f3f3'
TINT='#ececec'
PAPER='#ffffff'
SNOW='#ffffff'
TOTAL=53

for name,file in [(REG,'Regular'),(BOLD,'SemiBold')]:
    fm.registerFont(TTFont(name,str(ROOT/'atlas/fonts'/f'PublicSans-{file}.ttf')))


def pct(x,n=1):
    return down(100*Q(str(x)),n)+'%'


def doc(name):
    return BASE+'docs/'+name+'.md'


class Pages:
    """Positions are measured from the top left in points."""
    def __init__(self,path):
        os.environ["SOURCE_DATE_EPOCH"]=str(int(datetime(2026,12,31,tzinfo=timezone.utc).timestamp()))
        self.c=Canvas(str(path),pagesize=(W,H),invariant=1,pageCompression=1)
        self.c.setTitle('Quantum Ruler | Where must entanglement reach?')
        self.c.setCreator("Quantum Ruler "+__version__)
        self.c.setAuthor('Quantum Ruler contributors')
        self.c.setSubject('Spatial entanglement from spectra, spin registers and model bounds')
        self.i=0
        self.lines=[]

    def tx(self,x,y,s,size=10,font=REG,col=BODY,align='left',maxw=None):
        c=self.c
        width=fm.stringWidth(s,font,size)
        if maxw is not None and width>maxw+0.02:
            raise ArithmeticError((self.i,s,width,maxw))
        if font in (REG,BOLD):
            bad=''.join(k for k in s if not fm.getFont(font).face.charWidths.get(ord(k)))
            if bad:
                raise ValueError('missing glyphs '+repr(bad))
        if align=='right':
            x-=width
        elif align=='center':
            x-=width/2
        if x<25 or x+width>W-25 or not 20<=y<=775:
            raise ArithmeticError((self.i,'off page',x,y,s))
        c.setFillColor(HexColor(col))
        c.setFont(font,size)
        c.drawString(x,H-y,s)
        self.lines.append((round(x,2),round(y,2),round(width,2),size,s))
        return width

    def ln(self,x,y,u,v,col=GRID,w=.6):
        self.c.setLineWidth(w)
        self.c.setStrokeColor(HexColor(col))
        self.c.line(x,H-y,u,H-v)

    def rect(self,x,y,w,h,col):
        self.c.setFillColor(HexColor(col))
        self.c.rect(x,H-y-h,w,h,stroke=0,fill=1)

    def dot(self,x,y,r,col=BLUE):
        self.c.setFillColor(HexColor(col))
        self.c.circle(x,H-y,r,stroke=0,fill=1)

    def para(self,y,s,x=L,w=FULL,size=10.9,lead=15.3,col=BODY,font=REG,bottom=719):
        line=''
        for word in s.split()+[None]:
            if word is None or fm.stringWidth((line+' '+word).strip(),font,size)>w:
                self.tx(x,y,line,size,font,col,maxw=w)
                if y>bottom:
                    raise ArithmeticError((self.i,'paragraph overflow',y,bottom,line))
                y+=lead
                line=word
            else:
                line=(line+' '+word).strip()
        return y

    def link(self,x,y,txt,url,size=8.6):
        wid=self.tx(x,y,txt,size,BOLD,BLUE)
        self.ln(x,y+2,x+wid,y+2,'#b6b6b6',.45)
        self.c.linkURL(url,(x,H-y-3,x+wid,H-y+size),relative=0,thickness=0)
        return x+wid

    def start(self,field,tag,title):
        if self.i:
            self.end()
        self.i+=1
        self.lines=[]
        key=f'p{self.i}'
        self.c.bookmarkPage(key)
        self.c.addOutlineEntry(title,key)
        self.rect(0,0,W,H,PAPER)
        self.rect(L,29,25,11,BLUE)
        for i in range(5):
            x=L+3+i*4.6
            self.ln(x,29,x,35 if i%2==0 else 33,SNOW,1)
        self.tx(L+34,39,'Quantum Ruler',12.1,BOLD,INK)
        self.tx(RX,38,field.upper().replace("YB2BE2SIO7","Yb2Be2SiO7"),8.7,BOLD,GRAY,'right')
        self.ln(L,53,RX,53)
        self.tx(L,81,tag.upper(),9,BOLD,COPPER)
        self.tx(L,117,title,25.5,BOLD,INK,maxw=FULL)

    def end(self):
        # Check actual text boxes, including independently positioned columns.
        for i,(x,y,w,s,a) in enumerate(self.lines):
            for u,v,b,t,c in self.lines[:i]:
                if min(x+w,u+b)>max(x,u)+.5 and abs(y-v)<.82*min(s,t):
                    raise ArithmeticError(('overlap',self.i,a,c))
        self.ln(L,746,RX,746)
        self.tx(L,765,'Measurement guide     /     v'+__version__+'     /     1 January 2027',8.4,REG,GRAY)
        self.tx(RX,765,f'{self.i:02d}    /    {TOTAL}',8.7,BOLD,INK,'right')
        self.c.showPage()

    def sources(self,*pairs):
        x=L
        for label,url in pairs:
            x=self.link(x,729,label,url)+16
        if x-16>RX:
            raise ArithmeticError(('source width',self.i,x))

    def h(self,y,s,x=L):
        self.tx(x,y,s,14.4,BOLD,INK)

    def eq(self,y,s,hint):
        self.rect(L,y,FULL,58,LIGHT)
        self.rect(L,y,3,58,BLUE)
        self.tx(L+14,y+22,s,13.1,BOLD,BLUE,maxw=FULL-28)
        self.tx(L+14,y+43,hint,9.9,REG,GRAY,maxw=FULL-28)

    def table(self,y,head,rows,widths,ht=25,emphasis=-1,fs=10.3):
        if sum(widths)!=FULL:
            raise ValueError('incorrect table width')
        self.rect(L,y,FULL,23,INK)
        for i,row in enumerate([head]+rows):
            if i==1:
                y+=23
            elif i>1:
                y+=ht
            if i>0:
                self.rect(L,y,FULL,ht,(LIGHT if i-1==emphasis else SNOW if i%2 else '#f4f4f4'))
                self.ln(L,y+ht,RX,y+ht,GRID,.45)
            x=L
            for j,(w,val) in enumerate(zip(widths,row,strict=True)):
                col=SNOW if i==0 else BLUE if i-1==emphasis else BODY
                font=BOLD if i==0 or i-1==emphasis or j==0 else REG
                self.tx(x+9 if not j else x+w-9,y+(15.4 if i==0 else ht/2+3.65),
                        val,9.3 if not i else fs,font,col,'left' if j==0 else 'right',w-18)
                x+=w
        return y+ht

    def finish(self):
        self.end()
        if self.i!=TOTAL:
            raise ArithmeticError('page count')
        self.c.save()


def cover(p):
    p.start('Spatial entanglement in matter','Open instrument   /   Twelve material studies',
            'Where must entanglement reach?')
    p.para(151,'A neutron experiment averages over many spins. It can still rule out entire ways of dividing a crystal into independent quantum groups, even when the groups change from one component of the state to another.',
           size=13.1,lead=18.3,bottom=194)
    p.rect(L,220,FULL,196,INK)
    p.tx(63,243,'DIMPY     /     TWO-EXCHANGE MODEL     /     70 mK     /     ZERO FIELD',8.8,BOLD,'#b8b8b8')
    r=D['ideal'][0]
    for x,val,lab in [(62,str(r['rectangle_columns']),'consecutive rungs'),
                      (229,str(r['depth_lower']),'spins in one group'),
                      (391,'144.08','nm, nominal span')]:
        p.tx(x,288,val,30.2,BOLD,SNOW)
        p.tx(x,308,lab,10.5,REG,'#e0e0e0')
    dx=481/209
    for i in range(210):
        x=65+dx*i
        col='#e6e6e6' if i<r['rectangle_columns'] else '#727272'
        p.ln(x,338,x,361,col,.63)
        for y in (338,361):
            p.dot(x,y,1.1,col)
        if i%5==4:
            p.ln(x,371,x,379 if (i+1)%30==0 else 375,col,.75)
    for k in (1,30,60,90,120,150,180,210):
        p.tx(65+(k-1)*dx,394,str(k),8.3,REG,'#e5e5e5','center')
    p.h(450,'Why this number is conditional')
    p.para(473,'The marked segment illustrates a minimum shared block in the fitted equilibrium ladder. Its position can vary. The calculation requires a particular spin model. It does not locate 386 individually identified spins in a real crystal.',bottom=523)
    p.h(548,'What the neutron summaries establish')
    p.para(573,'A physical state with separable legs fits both selected DIMPY peak constraints. The published maps leave the question open. A matched experiment could rule out all such states. In a diamond register, two published data sets already give a conditional test of three-dimensional extent.',bottom=621)
    p.ln(L,633,RX,633)
    p.tx(L,650,'IN THIS BRIEF',8.9,BOLD,SEA)
    for x,y,label,page in [(L,663,'02   Meaning and proof',2),(L,676,'04   Measurements and controls',4),
                           (L,689,'06   Distance, temperature and field',6),
                           (L,702,'12   One register in three dimensions',12),
                           (L,715,'16   Site occupancy and hidden states',16),
                           (319,663,'20   Dimer pairs and magnetic work',20),
                           (319,676,'25   Diamond phase scans and field tests',25),
                           (319,689,'31   Germanium and spin cycles',31),
                           (319,702,'36   Thermal changes and magnetic entropy',36),
                           (319,715,'46   Two-sided cuts, spectra and field tests',46)]:
        span=p.tx(x,y,label,10.1,BOLD,INK)
        p.c.linkRect('',f'p{page}',(x,H-y-2,x+span,H-y+12),relative=0,thickness=0)
    p.sources(('Instrument and code',GH),('Evidence ledger',doc('evidence')),('Shape proof',doc('geometry')),
              ('DIMPY spectra',S['dimpy'][0]))


def logic(p):
    p.start('Meaning of a certificate','Theory   /   Product decompositions','The location can change')
    p.para(147,'A factor is a group of spins with its own quantum state in a product description. A mixed state can have many descriptions as random choices of products. The test must hold in every such description. Inside any one factor we allow arbitrary entanglement.',bottom=193)
    p.rect(L,215,FULL,148,LIGHT)
    for i,g in enumerate(([0]*6+[1]*4+[2]*5,[2]*3+[1]*6+[0]*6)):
        y=248+65*i
        p.tx(L+15,y+10,'Component '+str(i+1),10.1,BOLD,INK)
        colors=[BLUE,SEA,COPPER]
        for j,num in enumerate(g):
            x=180+j*25.8
            col=colors[num]
            p.ln(x,y,x,y+18,col,1.1)
            for k in [y,y+18]:
                if j and g[j-1]==num:
                    p.ln(x-25.8,k,x,k,col,1.5)
                p.dot(x,k,3.4,col)
    p.para(382,'Each connected block marks a group across both legs. The first six-rung block moves to the right. Real groups may also be disconnected.',size=9.8,lead=13.5,col=GRAY,bottom=403)
    p.h(437,'A lower bound on an unavoidable shape')
    p.para(461,'Label every spin by its factor. Let P(h) be the fraction of windows of h consecutive rungs with one label on all 2h sites, averaged over positions and mixture weights. The ladder theorem bounds it from a single energy limit.',bottom=501)
    p.eq(521,'P(h)  ≥  1  −  d / g  −  max(8, h − 1) × d / w        for h > 1',
         'd is the allowed energy above a bulk floor. g and w are costs of a split rung and a boundary.')
    p.para(602,'For one rung, omit the final term. In the 70 mK model, at least 97.29% of rung partners and 65.38% of all 64-rung windows share a factor. At 193 rungs the floor remains above 0.046%. The next length is unresolved.',bottom=647)
    p.para(667,'A shared factor need not leave its individual pairs entangled after the rest of the system is discarded. Page 5 gives an explicit example.',size=10.6,lead=15,col=SEA,font=BOLD,bottom=703)
    p.sources(('Full proof',doc('geometry')),('Direct static observable',doc('static')),('Result records',BASE+'reports/atlas.json'))


def thermal(p):
    p.start('DIMPY   /   Ladder','Equilibrium prediction   /   Zero field','How much length survives uncertainty?')
    p.para(147,'Use leg exchange between 1.36 and 1.48 meV and rung exchange between 0.80 and 0.84 meV. These fitted ranges are hypotheses. The estimates below cover the entire rectangle for an even periodic spin-half ladder in the bulk limit.',bottom=191)
    rows=[]
    for j,(a,b) in enumerate(zip(D['ideal'],D['illustrative'],strict=True)):
        rows.append((['70 mK','100 mK','1.50 K'][j],str(a['rectangle_columns']),str(a['depth_lower']),
                     str(b['rectangle_columns']),str(b['depth_lower'])))
    p.table(209,('Temperature','Ideal rungs','Ideal depth','Stress rungs','Stress depth'),
            rows,[109,95,99,109,108],ht=27,emphasis=0)
    p.para(337,'Depth counts spins in one factor. The stress case allows a collinear Dzyaloshinskii–Moriya interaction up to 0.026 meV per leg bond and an extra energy allowance of 0.0045 meV per spin. These totals have not been verified for a specific specimen.',size=10.1,lead=14,col=GRAY,bottom=376)
    p.h(409,'Why a short tile can constrain a macroscopic crystal')
    p.para(434,'Reflect a column and its time reverse to compare the whole system with small periodic rings. A split rung costs at least g = 0.030558 above the bulk floor in leg-exchange units. In a second reflection, mirror one leg onto the other. A color break now costs surface energy. Charging disjoint breaks gives w = 0.1632595.',bottom=495)
    p.para(514,'An explicit trial state and a bound on the thermal entropy give d below 0.000948508 at 70 mK. The comparison uses integer checks of all 4,714,154 symmetry classes in the central sector of the 32-spin ring. The optimization that proposed the trial can be replaced without changing the verification.',bottom=575)
    p.h(611,'Two-site states give a different map')
    p.para(635,'In the ideal 70 mK model the nearest leg and rung concurrence floors are 0.28137 and 0.01499. A positive concurrence means the two-spin state is entangled. The short diagonals are separable by the sublattice sign and rotation symmetries. These last symmetries may fail under extra interactions.',bottom=696)
    p.sources(('Exchange fit',S['dimpy'][0]),('70 mK setting',S['dimpy'][1]),('Thermal proof',doc('thermal')),
              ('Numerical checks',doc('numerics')))


def experiment(p):
    p.start('DIMPY   /   Measurements','Experimental design   /   Relative gain','How to rule out independent legs')
    p.para(147,'Let A and B be identical spin probes on opposite legs. If each leg is independent in every component, its fluctuations add. The quantum Fisher information of A minus B, divided by four, can never exceed the variance of A plus B.',bottom=190)
    p.eq(210,'Odd lower limit × tanh²(E / 2kT)   >   (1 + t) × even upper limit',
         'E is a true energy floor, T a temperature ceiling, k the Boltzmann constant and t an even-tail cap.')
    p.para(293,'Use thermal spin-only response in symmetrized units. Take E = 0.25 meV and allow missing even weight up to 20% of the seen even intensity. These are design choices. The ratio of corrected intensities must strictly exceed the following sufficient targets.',bottom=337)
    rows=[t for t in PL['parity_requirements'] if t['minimum_energy_meV']=='.25']
    p.table(357,('Temperature','0.07 K','0.50 K','1.50 K','2.50 K','4.00 K'),
            [('Odd / even',*[t['odd_over_even_must_exceed'] for t in rows if t['temperature_K']!='.1'])],
            [110,82,82,82,82,82],28,0)
    p.h(442,'A phase control is essential')
    p.para(466,'At h = 0.5, k = 0 in reciprocal lattice units, aim for l = 0.98464 and −0.72184. These are nominal odd and even centers. Interleave settings reflected about each parity phase, matching the underlying spin responses. Bound interference whenever cancellation cannot be demonstrated.',bottom=521)
    p.para(541,'A simulated separable thermal state gives a false positive when only the squared geometric leakage is corrected. The instrument now permits full coherent interference by default. Unmeasured even elastic or high-energy weight also needs an upper bound.',bottom=590)
    p.h(613,'A second experiment tests missing weight')
    p.para(637,'At 100 mK the ideal model requires an odd first-moment ratio of at least 4.42365 between π and zero. If the single-mode fit bounds the actual peak ratio by 4.16, at least 5.96% of the moment at π lies outside the peak. A 6.34% upward shift of the allowed peak ratio erases the guarantee. The fit does not exclude that bias.',bottom=704)
    p.sources(('Peak fit',S['dimpy'][2]),('Moment proof',doc('pole')),('Experiment plan',doc('experiments')),
              ('Interference control',doc('interference')))


def controls(p):
    p.start('Validation   /   Physical controls','Constructed states   /   No experimental claim','When every tested pair is separable')
    p.para(147,'The instrument should be able to detect a connection across two rows even if all the reduced pairs across those rows are separable. We built two examples that meet that test.',bottom=189)
    p.h(211,'1   A static measurement')
    p.para(235,'Make a ring of sixteen rungs from two eight-rung states. Average over independent spin rotations on the tiles and over translations. The most negative cross-leg dot product is about −0.24229. All cross-leg pairs are rotationally invariant and above the −0.25 entanglement threshold.',bottom=289)
    p.eq(309,'Test energy   =   mean leg dot product  +  (10 / 37) × mean rung dot product',
         'A nonnegative weighted sum W of the two neutron channels gives the same test as energy = 141/148 − W.')
    p.para(393,'An independent-leg explanation requires energy at least −0.46045. Our control gives a weighted signal between 1.415053 and 1.417054. Even using its lower end forces over 6.21% of rung partners into a common factor on average.',bottom=434)
    p.h(461,'2   A distance selected with twelve settings')
    p.rect(L,475,FULL,105,LIGHT)
    for row,desc in [(0,'Even grid'),(1,'Odd grid')]:
        y=500+31*row
        p.tx(L+15,y+3,desc,10,BOLD,INK)
        p.ln(148,y,541,y,'#a7a7a7')
        for i in range(12):
            x=148+i*393/12
            p.dot(x,y,4.05 if i%2==row else 1.9,(SEA if row==0 else BLUE) if i%2==row else '#a6a6a6')
    for i,label in [(0,'0'),(3,'π / 2'),(6,'π'),(9,'3π / 2'),(12,'2π')]:
        p.tx(148+i*393/12,560,label,9,REG,GRAY,'center')
    p.para(606,'Compare the thermally filtered odd-grid mean with the full even-grid mean. The phases cancel every displacement except odd multiples of six. A violation forces a shared factor spanning at least six steps. The actual distance could also be 18, 30 or another odd multiple.',bottom=654)
    p.para(671,'A chain of four-spin singlets passes this test with 3–7% intensity mixing. The targeted pair marginals remain separable. Removing the even-tail bound removes the decision.',size=10.5,lead=14.2,font=BOLD,col=SEA,bottom=706)
    p.sources(('Static example',doc('static')),('Grids proof',doc('grids')),('Model input',BASE+'examples/comb.json'),
              ('Code and tests',GH+'/tree/v'+__version__+'/tests'))


def directions(p):
    p.start('KCuF3   /   Spectral peak','Published value   /   Sensitivity analysis','How many spins does a peak require?')
    p.para(147,'At 6 K a later analysis of KCuF3 reports a normalized Fisher density of 3.72 ± 0.14 at the antiferromagnetic chain momentum. A single spin direction and a calibrated average over three directions obey different bounds.',bottom=191)
    p.h(218,'What the theorem uses')
    p.para(242,'For each orthogonal spin direction add both spatial quadratures of the Fisher information and divide by the number of spin halves. Average over the specified directions. Each row below assumes a valid lower bound on that observable.',bottom=289)
    settings=R['kcuf3']['rows']
    rows=[]
    for idx,label in [(1,'One error'),(2,'Two errors'),(4,'Two errors, 90% scale'),(6,'Two errors, 80% scale')]:
        row=settings[idx]
        rows.append((label,row['density_lower'][:5],*[str(r['depth_lower']) for r in row['bounds']]))
    p.table(304,('Assumption','Density','1 axis','2 axes','3 axes'),rows,
            [197,78,75,85,85],26,1)
    p.para(449,'The last three columns give minimum factor sizes. Subtract the indicated multiple of the printed error, then multiply by the scale. The assumptions have no assigned confidence level.',size=10,lead=14.1,col=GRAY,bottom=483)
    p.h(507,'Where the extra information comes from')
    p.para(531,'Complementary spin directions constrain each other. The largest three-direction density is at most (k + 4) / 3 for even k. For odd k above one, subtract 2 / (3k). The single-site cap is 2 / 3. These inequalities apply at arbitrary spatial phases and allow irregular factors.',bottom=582)
    p.para(606,'On the nominal copper grid, five spins must span about 7.03 Å or more. They need not all be on the same chain. A uniform average transverse to the chains would give a separate within-chain count.',bottom=645)
    p.para(669,'The experiment masked energies below 4 meV and scaled the inelastic sum to 0.75. Missing magnetic weight and polarization corrections can change these readings.',font=BOLD,size=10.5,col=SEA,lead=14.6,bottom=703)
    p.sources(('Reported value',S['kcuf3'][0]),('Original reduction',S['kcuf3'][1]),('Correction',S['kcuf3'][2]),
              ('Grid parameters',S['kcuf3'][3]),('Proof',doc('directions')))


def triangular(p):
    p.start('KYbSe2   /   Triangular layers','Published values   /   Sensitivity analysis','Beyond a triangular patch')
    p.para(147,'Can every quantum group fit inside one layer with diameter below three nearest-neighbor spacings? We enumerated 329 possible shapes with four to nine sites, including disconnected sets. Smaller groups obey analytic limits.',bottom=190)
    p.rect(L,210,FULL,153,LIGHT)
    ox,oy=157,281
    for b in range(-2,3):
        for a in range(-5,6):
            def site(i,j):
                return ox+24*(i-j/2),oy+24*sqrt(.75)*j
            x,y=site(a,b)
            if not 55<x<261:
                continue
            for da,db in [(1,0),(0,1),(1,1)]:
                u,v=site(a+da,b+db)
                if b+db<=2 and 55<u<261:
                    p.ln(x,y,u,v,'#c0c0c0')
            p.dot(x,y,2.35,'#898989')
    p.ln(133,281,205,281,BLUE,2.5)
    for x in [133,205]:
        p.dot(x,281,4.8)
    p.tx(169,344,'Three spacings',9.5,BOLD,BLUE,'center')
    p.tx(284,234,'WHAT THE LINE MEANS',8.8,BOLD,BLUE)
    p.para(258,'If the factor stays in one layer, a diameter bound requires two sites at least this far apart. They need not be directly entangled as a pair. A factor touching two layers also escapes the tested class.',x=284,w=257,size=10.5,lead=14.8,bottom=347)
    p.h(397,'An upper limit for every small patch')
    p.table(415,('Diameter below','One axis','Two axes','Three axes'),
            [('√7 times the spacing','4.51','3.14','2.51'),('3 times the spacing','5.15','3.42','2.82')],
            [196,102,108,114],26,1)
    p.para(514,'At the K point (1/3, 1/3), the reported 0.3 K value is 3.4 ± 0.2. With a defensible three-axis floor of 3.20, one group must have at least six spins and exceed the small-patch restriction. At 2.88 the same conclusion holds. With only two equal axes, 3.20 clears the weaker √7 test.',bottom=571)
    p.para(598,'The patch proof covers every true momentum within ±0.025 reciprocal units in each coordinate. The experimental bin alone cannot guarantee that support. The background, spin directions, g factors and absolute scale need independent control.',bottom=640)
    p.para(666,'At 2 K the reported 0.82 ± 0.04 would still detect entanglement for a true three-axis floor above 2 / 3. A single-axis reading remains inconclusive.',size=10.5,lead=14.2,col=SEA,font=BOLD,bottom=702)
    p.sources(('Spectra and settings',S['kybse2'][0]),('Published study',S['kybse2'][1]),
              ('Patch checker',BASE+'tools/triangular.py'),('Proof',doc('directions')))


def copper(p):
    p.start('Copper nitrate   /   Dimer pairs','Archive replay   /   Fit sensitivity','How many bonds carry entanglement?')
    p.para(147,'The intradimer spin dot product in a 0.3 K neutron fit is −0.9 ± 0.2. A pair of spin halves cannot go below −0.75. The central value demands a calibration check. Suppose the total error, including model bias, is at most 0.40.',bottom=195)
    p.eq(211,'Allowed dot product    [−0.75, −0.50]       |       At least half of the pairs',
         'A separable pair has singlet weight at most 1/2. Here the mean singlet weight is at least 3/4.')
    p.h(302,'One temperature curve, one unknown gain')
    left,right=78,535
    x=lambda t:left+(right-left)*t/7.5
    y=lambda f:459-147*f/.8
    for v in (0,.25,.5,.75):
        p.ln(left,y(v),right,y(v),COPPER if v==.25 else GRID,.85)
        p.tx(left-6,y(v)+3,f'{v:g}',8.6,REG,GRAY,'right')
    for t in range(8):
        p.tx(x(t),474,str(t),8.4,REG,GRAY,'center')
    p.tx(right,474,'K',8.4,BOLD,GRAY)
    for r in A['rows']:
        u=x(r['kelvin'])
        p.ln(u,y(r['lower']),u,y(r['upper']),BLUE,2.5)
        for v in [r['lower'],r['upper']]:
            p.ln(u-5,y(v),u+5,y(v),BLUE,1.6)
    p.para(497,'Intervals show the negative of the dimer dot product. Assume two printed errors per table entry, a shared gain and the cold constraint above. The intervals stay above the pair threshold through about 3 K.',size=10.2,col=GRAY,lead=14.4,bottom=535)
    p.para(558,'Near 7 K the gain-independent upper bound is 0.247014. With equivalent, rotationally invariant dimers this implies separability of the dimer marginals. A 1.21% change in the warm-to-peak ratio could erase this result.',bottom=598)
    p.h(622,'A conditional operational consequence')
    p.para(646,'For a cut through all dimers, two recurrence rounds and hashing can distill at least 0.0504 ideal Bell pairs per original dimer per independent copy. This allows correlations among dimers in one specimen. It requires ideal local operations on each side of the cut and many independent copies of the crystal.',bottom=704)
    p.sources(('Original fit',S['copper_nitrate'][0]),('Tutorial',S['copper_nitrate'][2]),
              ('Data', 'https://github.com/asche1/EntanglementWitnessesTutorial/tree/9b1d5ebeb066cd1de029c0edf9eedb516d6f7274'),
              ('Earlier detection','https://arxiv.org/abs/quant-ph/0410138'),('Protocol proof',doc('matching')))


def field(p):
    p.start('BPCB   /   Field dependence','Equilibrium prediction   /   Strong-rung ladder','Across the critical field')
    p.para(147,'BPCB has a fitted zero-temperature critical field of 6.66 ± 0.06 tesla along the b axis. The neutron experiment sampled both sides. Can opposite spins on a rung stay entangled as the magnetization turns on?',bottom=193)
    p.h(219,'Lower bounds on mean rung concurrence at 0.35 K')
    x=lambda h:86+448*(h-6)
    y=lambda c:414-172*c/.8
    p.rect(x(6.60),242,x(6.72)-x(6.60),172,'#e8e8e8')
    for j in range(5):
        p.ln(x(6),y(.2*j),x(7),y(.2*j),GRID)
        p.tx(x(6)-10,y(.2*j)+3,f'{j/5:g}',9.1,REG,GRAY,'right')
    for row in B['settings'][:5]:
        h=float(Q(row['field_T']))
        c=float(row['mean_concurrence_lower'])
        p.ln(x(h),414,x(h),y(c),BLUE,1.2)
        p.dot(x(h),y(c),4.4)
        p.tx(x(h),y(c)-10,down(Q(row['mean_concurrence_lower']),3),9.5,BOLD,BLUE,'center')
        p.tx(x(h),431,f'{h:.2f} T',9.2,REG,GRAY,'center')
    p.para(458,'The shaded band marks the reported critical-field interval. The points are conditional model bounds at the measured fields. Finite temperature rounds the response.',size=10.2,lead=14.2,col=GRAY,bottom=490)
    p.para(513,'A free-energy comparison with a weaker rung exchange guarantees concurrence above 0.392 throughout 6–7 T. At 6.5 T the floors remain above 0.466 at 0.75 K and 0.199 at 2.5 K. Lower bounds by themselves cannot show a decrease.',bottom=554)
    p.h(582,'How to establish a change')
    p.para(606,'At 17 T and 0.35 K, the same model gives an upper bound of 0.000016231. This high-field extrapolation and the low-field lower bounds are disjoint. Magnetometry near saturation could replace the extrapolation if axial symmetry is established.',bottom=657)
    p.para(676,'Assumed exchange ranges in kelvin are 3.51–3.57 along the legs and 12.61–12.73 on rungs, with magnetic g between 2.13 and 2.19.',size=10.4,col=SEA,font=BOLD,bottom=705)
    p.sources(('Measured settings',S['bpcb'][0]),('Exchange values',S['bpcb'][1]),('ISIS catalogue',S['bpcb'][2]),
              ('Finite-temperature proof',doc('thermal')))



def four(p):
    p.start('BPCB   /   Four-spin marginals','A stronger question   /   Two fitted models','Four spins after tracing out the rest')
    p.para(147,'Pick two neighboring rungs. Discard every other spin. Could the four spins left be described as a mixture of states, each split into two independent groups? We allow the grouping to change from term to term.',bottom=194)
    p.rect(L,209,FULL,104,TINT)
    for i,group in enumerate([(0,),(1,),(2,),(3,),(0,1),(0,2),(0,3)]):
        x=83+i*74.1
        p.ln(x-14,237,x+14,237,'#a6a6a6')
        p.ln(x-14,265,x+14,265,'#a6a6a6')
        for a in [-14,14]:
            p.ln(x+a,237,x+a,265,'#a6a6a6')
        for j in range(4):
            px,py=x-14+28*(j//2),237+28*(j%2)
            p.dot(px,py,5.3,BLUE)
            if j not in group:
                p.dot(px,py,3.9,SNOW)
        p.tx(x,295,'1 + 3' if i<4 else '2 + 2',9.2,BOLD,INK,'center')
    p.para(335,'Each drawing shows one of the seven possible splits. Filled and open dots show the groups. A common inequality tests every split and every mixture of them.',size=10.2,lead=14.3,col=GRAY,bottom=360)
    p.h(396,'How much of each four-spin state must be genuine?')
    rows=[]
    for i in [0,2,3,4]:
        r=B['settings'][i]
        other=B['anisotropic'][i+1]
        rows.append((f"{float(Q(r['field_T'])):g} T",pct(r['four_spin_weight_lower'],2),
                     pct(other['four_spin_weight_lower'],2),down(Q(other['biseparable_margin_K']),5)+' K'))
    p.table(414,('Field at 0.35 K','Isotropic','Anisotropic','Anisotropic margin'),rows,
            [127,100,112,181],24,2)
    p.para(555,'The percentages bound the minimum weight remaining after removing as much of the state as possible in mixtures of splits. Both uniform models force genuine entanglement on each translated plaquette across 6–7 T. Neighboring plaquettes overlap.',bottom=607)
    p.para(625,'One published anisotropy fit allows opposite exchange twists on the two legs. The bound covers every common axis. At 7 T, unmodeled effects costing just 0.00284 K per spin could erase the guarantee. Other mechanisms also fit the experiment.',bottom=674)
    p.para(692,'These predictions can be challenged with magnetic polarization and static bond measurements.',size=10.2,col=SEA,font=BOLD,bottom=710)
    p.sources(('Anisotropy study',S['bpcb'][3]),('All seven cuts',doc('plaquettes')),('Orientation proof',doc('twists')),
               ('Direct test',BASE+'quantum_ruler/plaquettes.py'))


def square(p):
    p.start('CFTD   /   Square lattice','Equilibrium prediction   /   Spatial topology','When paths and loops are insufficient')
    p.para(147,'An entangled group could contain hundreds of spins and still fit along a winding path. A branching test asks a different question. Must one site share a quantum factor with at least three nearest neighbors?',bottom=192)
    p.rect(L,212,FULL,155,TINT)
    for a in range(9):
        for b in range(5):
            x,y=66+24*a,237+25*b
            if a<8:
                p.ln(x,y,x+24,y,'#c2c2c2')
            if b<4:
                p.ln(x,y,x,y+25,'#c2c2c2')
            p.dot(x,y,2.35,'#a1a1a1')
    for x,y in [(138,287),(162,262),(162,312)]:
        p.ln(162,287,x,y,SEA,2.8)
        p.dot(x,y,5.5,SEA)
    p.dot(162,287,5.7,SEA)
    p.tx(300,240,'ONE JUNCTION',9.1,BOLD,SEA)
    p.para(264,'Draw an edge when neighboring spins have the same factor label. This is a statement about the whole decomposition. The edges need not be entangled two-spin states.',x=300,w=241,size=10.8,lead=15.3,bottom=345)
    p.h(401,'A threshold with no model temperature')
    p.para(425,'Add the dot products of every nearest-neighbor pair once and divide by the number of spins. If all components use paths and cycles alone on an even periodic square net, this quantity is at least −0.58408. Only a static scalar average is needed to test that inequality.',bottom=470)
    rows=[]
    for i in [0,1,2,3,4,5]:
        r=P[i]
        bound=r['decision']=='excluded'
        rows.append((str(float(Q(r['temperature_K']))).removesuffix('.0')+' K',
                     '0.46' if i%2 else '0',pct(r['junction_sites_lower'],2) if bound else 'Open',
                     pct(r['sites_in_branched_components_lower'],2) if bound else 'Open'))
    p.table(492,('Temperature','DM cap (meV)','Junctions','Sites in branched groups'),rows,
            [112,114,104,190],21,0,9.9)
    p.para(667,'Here the energy comes from fitted exchanges and equilibrium, with a collinear anisotropy stress case. The 8 K row uses a separate fit. All percentages are lower bounds on site fractions averaged over components.',size=10.1,col=GRAY,lead=14.4,bottom=706)
    p.sources(('Polarized spectra',S['cftd'][0]),('Earlier fit',S['cftd'][1]),('Branching proof',doc('plane')))



def register(p):
    p.start('Diamond   /   State preparation','Experimental record   /   Assumed errors','One preparation, seven qubits')
    p.para(148,'A nitrogen-vacancy center in diamond lets experimenters control an electron, a nitrogen nucleus and eight carbon nuclei. The material was held at 3.7 K. Here the question concerns a deliberately prepared state inside a solid.',bottom=193)
    p.rect(L,206,FULL,94,INK)
    p.tx(62,226,'SEVEN-QUBIT TARGET     /     EXPERIMENTAL REGISTER LABELS',8.7,BOLD,'#b8b8b8')
    r=R['diamond']['scenarios'][2]
    g=r['groups'][4]
    for i,s in enumerate(g['sites']):
        color='#ffffff' if s.startswith('C') else '#b8b8b8'
        x=84+i*74
        p.dot(x,256,11,color)
        p.tx(x,259.5,{'14N':'N'}.get(s,s),9.8,BOLD,INK,'center')
        key=R['diamond']['join'].get(s)
        caption='Site '+str(key['site']) if key else ('Electron' if s=='e' else 'Nitrogen')
        p.tx(x,286,caption,9.1,REG,SNOW,'center')
    p.para(322,'Labels starting with C identify the five carbons. Their precession frequencies in two electron states match identical entries in the imaging study. Positions above indicate preparation order only.',size=10.1,col=GRAY,lead=14,bottom=350)
    p.h(385,'An overlap test against every way to split the qubits')
    p.para(408,'The target is an equal coherent sum of two opposite strings. Any state separable across any nontrivial cut has target overlap at most one half. An overlap of at least g therefore forces at least 2g − 1 weight on genuinely entangled vectors in every pure-state ensemble.',bottom=460)
    p.table(478,['Qubits']+[str(len(v['sites'])) for v in r['groups']],
            [['Overlap floor']+[f"{float(Q(v['ghz_floor'])):.3f}" for v in r['groups']],
             ['Genuine weight']+[pct(v['genuine_weight_lower']) for v in r['groups']]],
            [118]+[67]*6,ht=24,emphasis=1)
    p.para(572,'These are separate preparations. A zero floor for eight qubits leaves that case open. For seven, the figure caption reports 0.589(5) and Table S8 gives 0.615(5). We keep the lower endpoint across both sources, then allow two printed errors and a further 0.01. The resulting floor is 0.569.',size=10.6,lead=14.5,bottom=620)
    p.para(646,'The 13.8% guarantee assumes one common prepared state and an error budget covering readout, conditioning, echo effects, leakage and drift. The papers do not establish that joint coverage. The five-carbon reduction could itself be separable.',size=10.6,lead=14.5,bottom=701)
    p.sources(('Register and supplement',S['diamond'][0]),('Imaging study',S['diamond'][3]),
              ('State proof',doc('register')),('Site data',BASE+'quantum_ruler/data/diamond.json'))


def slab_figure(p,center,points,names):
    """Show the actual certified placement edge on to an attaining plane."""
    from itertools import combinations
    from math import cos, sin, pi, hypot
    def inner(u,v):return sum(x*y for x,y in zip(u,v))
    def cross(u,v):
        a,b,c=u
        x,y,z=v
        return (b*z-c*y,c*x-a*z,a*y-b*x)
    def unit(a):return tuple(x/hypot(*a) for x in a)
    def spread(n):
        z=[inner(x,n) for x in points]
        return (max(z)-min(z))**2/inner(n,n)
    delta=[tuple(i-j for i,j in zip(u,v)) for u,v in combinations(points,2)]
    n=unit(min((cross(a,b) for a,b in combinations(delta,2) if any(cross(a,b))),key=spread))
    u=unit(max((cross(a,n) for a in delta),key=lambda a:inner(a,a)))
    v=cross(n,u)
    plane=[tuple(x*cos(t*pi/180)+y*sin(t*pi/180) for x,y in zip(u,v)) for t in range(180)]
    x=max(plane,key=lambda e:min(abs(inner(e,d)) for d in delta))
    def norm(k):
        z=[inner(c,k) for c in points]
        return [t-(min(z)+max(z))/2 for t in z]
    xx,yy=norm(x),norm(n)
    m=103/max(xx)
    if min(abs(a-b) for a,b in combinations(xx,2))*m<15:
        raise ArithmeticError("labels too close")
    h=max(yy)*m
    if h>34:
        raise ArithmeticError("slab too thick for layout")
    y=289
    p.rect(center-121,y-h,242,2*h,LIGHT)
    for dy in {-h,h}:
        p.ln(center-121,y+dy,center+121,y+dy,BLUE,1)
    for j,(a,b,k) in enumerate(zip(xx,yy,names)):
        horizontal,vertical=center+m*a,y-m*b
        p.dot(horizontal,vertical,5,SNOW)
        p.dot(horizontal,vertical,3.7,COPPER if k=='N' else BLUE)
        pos=vertical+(-10 if b>=-1e-9 else 17)
        if 'N' in names:
            pos=(y-h-10 if b>=-1e-9 else y+h+17)
        p.tx(horizontal,pos,k,9.2,BOLD,INK,'center')
    x0,y0=center-117,349
    length=.25*m/.0891
    p.ln(x0,y0,x0+length,y0,GRAY,.8)
    for stop in (x0,x0+length):
        p.ln(stop,y0-3,stop,y0+3,GRAY,.8)
    p.tx(x0+length+7,y0+3,'0.25 nm',8.2,REG,GRAY)
    return 2*h/m*.0891


def network(p):
    p.start('Diamond   /   Geometry','Resonance data   /   Integer search','Could the five carbons fit in a plane?')
    p.para(148,'The imaging study measured pair couplings on 27 carbons. A lattice search asks what is unavoidable across every placement consistent with the tolerances. No coordinate fit enters. A flat assignment survives 48 readings. Two further readings at site 13 remove it.',bottom=193)
    e=R['diamond']['embedding']
    b=e['network']['all_readings']
    for c,lab,order,placement,bound in [
            (172,'48 READINGS    /    PLANE SURVIVES',e['order'],e['coplanar_placement'],'0'),
            (440,'108 READINGS    /    THINNEST SLAB',b['order'],b['width']['witness'],b['width']['lower_nm'])]:
        p.tx(c,218,lab,8.7,BOLD,SEA,'center')
        coords=[placement[order.index(k)] for k in e['active_cluster_indices']]
        actual=slab_figure(p,c,coords,['C1','C2','C3','C5','C6'])
        if abs(float(bound)-actual)>1e-8:
            raise ArithmeticError('incorrect slab plot')
    p.para(376,'Actual admissible assignments viewed edge on. Each uses its own scale bar. The planes are free to rotate. The point set giving minimum diameter may differ from the one giving minimum width.',size=10.1,lead=14,col=GRAY,bottom=407)
    p.h(436,'Minimum distances in nanometers')
    rows=[]
    for section in (e,e['extra_rounding']):
        net=section['network']
        for k in (net['all_readings'],net['without_19']['all_readings']):
            rows.append([('Main' if section is e else 'Wider rounding'),str(k['count_readings']),
                         '5' if 19 in k['order'] else '4',k['width']['lower_nm'][:6],k['diameter']['lower_nm'][:6]])
    p.table(454,['Tolerances','Readings','Carbons','Width','Diameter'],rows,
            [144,92,86,99,99],ht=22,emphasis=0)
    p.para(593,'Use a diamond grid with step at least 0.0891 nm and a [111] field. A dipolar frequency may differ by two printed errors plus 1.5% of its center and 0.55 Hz. The wider case adds 1.5 units of the last digit. Allow a coupling coefficient from 5,340 to 5,370 Hz on each edge.',size=10.5,lead=14.5,bottom=642)
    p.para(661,'The 99-reading rows exclude imaging site 19, flagged by a later study. The other four carbon labels still require three dimensions. These geometry bounds concern ideal sites and require simultaneous limits on systematics. A displacement of each site by r can lower either bound by 2r.',size=10.5,lead=14.5,bottom=705)
    p.sources(('Imaging tables',S['diamond'][3]+'#page=13'),('Later study',S['diamond'][5]),
              ('Lattice proof',doc('lattice')),('Full graph',doc('network')),('Placements',BASE+'quantum_ruler/data/embedding.json'))


def deletion(p):
    p.start('Diamond   /   Experiment design','Carbon-only test   /   Repeat measurement','Which coupling should be measured again?')
    p.para(150,'Drop any one of the 108 readings. With the main limits a plane remains impossible in all 108 tests. With wider rounding, only one deletion permits a plane. It removes the coupling of imaging sites 9 and 12, the register spins C1 and C3.',bottom=197)
    p.rect(L,218,FULL,167,INK)
    p.tx(64,242,'IDEAL DIPOLAR MAGNITUDE    /    Hz',8.8,BOLD,'#b8b8b8')
    sx=lambda f:65+f*135
    for v in [0,.5,1,1.5,2,2.5,3,3.5]:
        p.ln(sx(v),263,sx(v),345,'#4c4c4c',.65)
        p.tx(sx(v),365,f"{v:g}",9.1,REG,SNOW,'center')
    p.ln(sx(.81977127),282,sx(.82437674),282,'#a5a5a5',13)
    p.ln(sx(.822),274,sx(.822),290,'#a5a5a5',2.2)
    p.tx(sx(.822)+12,286,'Every surviving plane    /    0.81977 to 0.82438',10.2,BOLD,'#a5a5a5')
    p.tx(64,331,'Reported mean with wider limits',9.8,REG,SNOW)
    p.ln(sx(1.7972),327,sx(3.2428),327,'#c0c0c0',3.7)
    for v in [1.7972,3.2428]:p.ln(sx(v),320,sx(v),334,'#c0c0c0',1.7)
    p.dot(sx(2.52),327,4.5,SNOW)
    p.tx(sx(2.52),313,'2.52',9.4,BOLD,SNOW,'center')
    p.h(424,'A narrow prediction from the missing edge')
    p.para(448,'Eight distinct five-carbon tuples admit a completion. In our coordinate frame every one has the same 9–12 displacement, (9, 9, −13) quarter-cell steps. Its squared length is 331. The square of the sum of its components is 25. These two integers fix the angular and radial dependence.',bottom=499)
    p.eq(514,'Flat prediction    =    coefficient × 306 / (331² × √331)',
         'A trusted repeat with a true lower limit of 0.82437674 Hz suffices to rule out this entire interval.')
    p.para(600,'The printed mean is 2.52(6) Hz. With wider limits its lower endpoint is 1.7972 Hz. That uses the original data again. An independent check should relabel both spins, interleave the two electron states and vary the refocusing sequence. Bound the total error relative to an ideal dipole.',bottom=652)
    p.para(677,'The widths on the previous page require all retained readings. Page 28 shows how two existing nitrogen measurements rule out the eight planes even with one arbitrary pair error.',size=10.4,col=GRAY,lead=14.5,bottom=709)
    p.sources(('Deletion proof',doc('network')),('Repeat calculator','https://nazeeh111.github.io/quantum-ruler/#repeat'),
              ('Code',BASE+'quantum_ruler/network.py'),('Data',BASE+'quantum_ruler/data/frequencies.json'))


def assisted(p):
    p.start('Diamond   /   Operations','Conditional prediction   /   Testable in the register','What does one helper spin buy?')
    p.para(149,'Use a separate three-qubit preparation with the electron and two carbon nuclei, C2 and C5. The proposed experiment compares keeping the electron long enough to measure it against losing it before any correction.',bottom=192)
    s=R['diamond']['scenarios'][2]
    g=s['groups'][0]
    p.rect(L,213,FULL,128,LIGHT)
    p.tx(62,237,'PAIR CONCURRENCE    /    0 TO 1',9,BOLD,BLUE)
    sx=lambda f:206+332*f
    for v in [0,.25,.5,.75,1]:
        p.ln(sx(v),248,sx(v),314,GRID,.7)
        p.tx(sx(v),327,f'{v:g}',8.9,REG,GRAY,'center')
    for i,(caption,a,b,k) in enumerate([('Lose the electron first',0,float(g['pair_concurrence_missing_upper']),COPPER),
                                        ('Measure and correct',float(g['pair_concurrence_after_lower']),1,BLUE)]):
        y=265+34*i
        p.tx(62,y+4,caption,10,BOLD,INK)
        p.ln(sx(a),y,sx(b),y,k,7)
    p.para(365,'A concurrence of zero means the pair is separable. The bars show allowed ranges under an overlap floor of 0.921. Their gap is at least 0.30252 in this example.',size=10.3,lead=14,col=GRAY,bottom=396)
    p.h(426,'An operational comparison')
    p.para(450,'Measure the electron in the complementary basis. If its outcome has negative sign, flip the phase of one nucleus. Keep every trial. The resulting pair has concurrence at least 0.842. This assumes ideal correction on the same input.',bottom=503)
    p.para(522,'Without the electron, any deterministic operation on the survivors that preserves separability has output concurrence below 0.53948. This follows from fidelity with the ideal state after the loss. No access to an external correlated system is allowed. The comparison has yet to be measured.',bottom=580)
    p.h(609,'Why 45 pair experiments cannot make one map')
    p.para(632,'Each pair was prepared separately. At the same assumed fidelity error levels the 45 intervals require at least nine distinct output states. Nine suffice for the scalar constraints by placing disjoint target pairs together. This result relies on common qubit labels and a shared measurement model.',bottom=702)
    p.sources(('Register paper',S['diamond'][0]),('Proof and sharp controls',doc('register')),
              ('Fidelity data',BASE+'quantum_ruler/data/diamond.json'))


def orbital(p):
    p.start('Sr2CuO3   /   X-ray spectroscopy','Published thresholds   /   Normalization','What if a site has no spin?')
    p.para(148,'In a copper orbital an empty or doubly occupied site carries no spin. A singly occupied site carries spin one half. A site can participate in a coherent superposition of occupations. Assuming one fixed spin per site can give the wrong normalization.',bottom=195)
    p.eq(207,'Signal per active site    =    filtered peak / total magnetic intensity',
         'The denominator includes the whole zone, both energy signs and elastic weight in the same units.')
    p.para(290,'Each direction contributes one quarter of the mean active fraction to the integrated intensity. The same fraction bounds the available spin fluctuations in a product description. It cancels from their ratio. The claim concerns groups of orbital sites, with charge degrees of freedom retained.',bottom=348)
    p.h(378,'Minimum number of sites in one required group')
    tab=R['sr2cuo3']['rows']
    rows=[]
    for i in [0,4,5,7,11,12]:
        v=tab[i]
        rows.append([v['temperature_K']+' K',pct(v['retain'],0),pct(v['tail'],0),
                     '> '+v['bounds'][0]['ratio_lower'],*[str(z['depth_lower']) for z in v['bounds']]])
    p.table(397,['Sample','Retain','Extra','Ratio','1 axis','2 axes','3 axes'],rows,
            [82,68,66,88,68,74,74],ht=21,emphasis=1,fs=10)
    p.para(575,'Retain is the guaranteed share of the filtered numerator. Extra is the maximum unseen total relative to the seen total. The experimental thresholds exceed 6 and 4 in the authors’ interpretation. The reduction depends on a model for isolating the magnetic response.',size=10.2,lead=14,bottom=622)
    p.para(644,'Using one measured component for the three-axis mean requires spin isotropy. Inclusive thresholds of 6 and 4 would give 14 and 8 sites at full transfer. Placing the entire count on one chain additionally requires single-chain information or precise transverse averaging. The two lower bounds cannot establish a loss with warming.',size=10.3,lead=14.4,bottom=705)
    p.sources(('Measurement and analysis',S['sr2cuo3'][0]),('Site theorem',doc('occupancy')),
              ('Operator proof',doc('directions')),('Calibration example',BASE+'examples/orbital.json'))


def probe(p):
    p.start('Spatial search   /   Controls','Synthetic data   /   Exact certificate','A probe that can see past pairs')
    p.para(150,'Use ten sites separated by two lattice steps. Look for a single group that meets at least three of them and spans at least four lattice steps. In the trial state, every two-spin reduced state is separable.',bottom=194)
    rec=json.loads((ROOT/'reports/window.json').read_text())
    p.rect(L,208,FULL,177,LIGHT)
    p.tx(62,230,'OPTIMIZED PROBE    /    SIGNED WEIGHTS',8.8,BOLD,BLUE)
    p.ln(62,294,550,294,GRAY,.65)
    for i,v in enumerate(rec['weights']):
        x=82+i*49.6
        h=52*v/1000000
        p.rect(x-12,294-max(h,0),24,abs(h),BLUE if v>0 else COPPER)
        p.tx(x,367,str(rec['positions'][i]),9.2,REG,GRAY,'center')
    p.para(410,'The horizontal scale gives lattice offsets. Positive and negative weights select a staggered pattern. Tapering the ends increases the guaranteed score when each input moment may move by 1/3000.',size=10.1,lead=14,col=GRAY,bottom=440)
    p.table(458,['Probe','Score floor','Restricted ceiling','Exclusion'],
            [['Equal magnitude',down(Q(rec['alternating_box_score_lower']),6),'2','Open'],
             ['Optimized',down(Q(rec['box_score_lower']),6),'2','Yes']],
            [156,105,142,117],ht=24,emphasis=1)
    p.para(556,'The optimized score is within one billionth of the best guaranteed score over this box of input intervals. A separate partition inequality forces at least 0.8302% of translations, averaged over components, to meet the target. Optimality of the score does not imply optimality of this fraction.',bottom=606)
    p.h(639,'A second control tests incomplete spectra')
    p.para(663,'A ring of eight spins has a known dimer decomposition with half of its adjacent positions joined. With one elastic remainder hidden and uncertainties on seven detector rows, the joint optimization still guarantees more than 46.99%. Both controls are simulations.',size=10.5,lead=14.3,bottom=707)
    p.sources(('Method and partition test',doc('probes')),('Optimized certificate',BASE+'reports/window.json'),
              ('Ring certificate',BASE+'reports/ring.json'))


def spectra_limits(p):
    p.start('DIMPY   /   Identifiability','Adversarial constructions   /   Limits of inference','What could imitate the measurements?')
    p.para(149,'A weak bound alone cannot tell us whether a physical alternative exists. Here a rotationally invariant four-spin Hamiltonian produces the two selected DIMPY peak constraints at 100 mK while the two legs remain separable.',bottom=195)
    p.table(211,['Selected line','Energy (meV)','Folded mass','After quadrature'],
            [['Zero momentum','1.55','0.023810','0.011905'],
             ['Momentum π','0.33','0.428571','0.214286']],
            [154,115,110,141],ht=25)
    p.para(309,'The mass ratio is about 18. Multiplication by 0.33 meV gives 5.94 meV, inside the permitted interval from 5.41 to 6.49. This Gibbs state has extra spectral lines, including a weak transition near 0.301 meV at π. Resolving that region could test this particular construction.',bottom=369)
    p.h(397,'A harder case for one measured spin direction')
    p.para(421,'Now take 32 rungs with unrestricted many-spin interactions. Build a separable state whose longitudinal pole samples the fitted dispersion at one common arbitrary scale. Then apply a phase gate on each edge of a cycle through all 64 spins and transform the Hamiltonian with it.',bottom=477)
    p.rect(L,501,FULL,81,INK)
    for i in range(32):
        x=63+i*15.45
        p.ln(x,523,x,552,'#a8a8a8',.9)
        if i<31:
            p.ln(x,523,x+15.45,552,'#a8a8a8',.9)
        p.dot(x,523,3.1,SNOW)
        p.dot(x,552,3.1,'#ffffff')
    p.tx(63,573,'Each upper site also connects to the next lower site. The last connection wraps to the start.',8.9,REG,SNOW)
    p.para(608,'These gates commute with every measured longitudinal spin. The two models have identical longitudinal spectra. At the design temperature the partner needs more than 99.999% genuine 64-spin weight in every pure ensemble, despite separable reduced pairs.',bottom=661)
    p.para(684,'Both constructions are examples of ambiguity. Neither establishes agreement with all DIMPY measurements. The second is anisotropic and has strong additional intensity at 4 meV.',size=10.1,lead=14,col=GRAY,bottom=710)
    p.sources(('Endpoint input',BASE+'examples/unknown.json'),('Peak fit',S['dimpy'][2]),
              ('Four constructions',doc('limits')),('Transition checks',BASE+'tests/test_twins.py'))


def hidden(p):
    from math import log
    p.start('Theory   /   Inverse problem','Constructed Hamiltonians   /   Eight spins','One spectrum, two thresholds')
    p.para(149,'Take four rungs with two spins each. Two Hamiltonians give identical spin spectra for every temperature, polarization and field shared within each rung. Their exact separability thresholds across the two legs differ at zero field.',bottom=196)
    p.rect(L,214,FULL,171,LIGHT)
    p.tx(62,237,'ZERO FIELD    /    DIMENSIONLESS INVERSE TEMPERATURE     16J / kT',8.7,BOLD,BLUE)
    sx=lambda b:129+192*b
    for i,tag in enumerate(('E','O')):
        y=276+41*i
        v=log(3 if not i else 5)
        p.tx(63,y+3.6,'Model '+tag,10.1,BOLD,INK)
        p.ln(sx(0),y,sx(v),y,'#b4b4b4',8)
        p.ln(sx(v),y,sx(2.1),y,BLUE,8)
        p.dot(sx(v),y,4.1,INK)
        p.tx(sx(v),y-11,'ln 3' if not i else 'ln 5',9.5,BOLD,INK,'center')
    t=sx(8*log(7/6))
    p.ln(t,255,t,332,COPPER,1.5)
    for z in (0,.5,1,1.5,2):
        p.tx(sx(z),347,f"{z:g}",8.7,REG,GRAY,'center')
    p.tx(63,370,'Gray is separable. Black is entangled. Moving right cools the system. The line marks the example.',9.4,REG,GRAY)
    p.h(416,'The measurement always misses a swap')
    p.para(440,'Exchanging the two spins on any single rung changes one model into the other. For any combination of three local spin insertions, at least one rung is untouched. Exchanging there leaves all three operators and the applied fields unchanged. Their time correlations must match.',bottom=496)
    p.para(517,'Write the horizontal variable as 16J / kT, where J is the common interaction strength. Between ln 3 and ln 5, E is entangled while O has an explicit decomposition into products of complete legs. The construction uses four-spin interactions and makes no microscopic claim for DIMPY.',bottom=576)
    p.h(605,'How to tell them apart')
    p.para(629,'Multiply the Pauli X outcomes on the four sites of a leg. At the marked temperature this expectation is about 0.123 in E and zero in O. To test separability itself, project locally onto the two positive parity sectors of each leg. In E the resulting fidelity is about 0.285, above the separable ceiling of 0.25.',bottom=704)
    p.sources(('Exact thresholds',doc('rungs')),('Calculation',BASE+'reports/swaps.json'),
              ('Matrix tests',BASE+'tests/test_rungs.py'),('Interactive view','https://nazeeh111.github.io/quantum-ruler/#swaps'))



def dimer_weight(p):
    from quantum_ruler.quartet import critical
    t=float(critical()[1])
    p.start('Two dimers   /   Exact local test','New analysis   /   Two measured correlations',
            'What two correlations can force')
    p.para(150,'Trace out the rest of a material and keep four spins in order A, B, C, D. A biseparable state mixes products across any of seven cuts. Can two numbers rule out all those mixtures and tell us the minimum weight that must remain genuinely four-partite?',bottom=193)
    p.rect(L,211,FULL,219,SNOW)
    x=lambda q:89+243*q*6
    y=lambda a:392-364*a
    p.tx(63,231,'BRIDGE ALIGNMENT    a',8.4,BOLD,GRAY)
    for v in (0,.1,.2,.3,.4):
        p.ln(x(0),y(v),x(1/6),y(v))
        p.tx(78,y(v)+3,f"{v:.1f}",8.5,REG,GRAY,'right')
    for v in (0,.05,.1,.15):
        p.tx(x(v),406,f"{v:.2f}",8.4,REG,GRAY,'center')
    p.tx(207,422,'Mean triplet probability q',8.5,BOLD,GRAY,'center')
    for i in range(241):
        q=i/1440
        a=q/2+sqrt(.75*q*(1-q))
        p.ln(x(q),y(2*t*q),x(q),y(a),'#e4e4e4',1.7)
        if i:
            p.ln(px,py,x(q),y(a),BLUE,1.15)
        px,py=x(q),y(a)
    p.ln(x(0),y(0),x(1/6),y(t/3),COPPER,1.6)
    p.dot(x(.013),y(.045),4,SEA)
    p.tx(355,256,'Physically allowed',10.8,BOLD,BLUE)
    p.para(273,'The upper curve is attainable in the spin-zero sector. Points above it are impossible.',x=355,w=193,size=9.8,lead=13.1,bottom=315)
    p.tx(355,333,'Genuine weight required',10.8,BOLD,COPPER)
    p.para(350,'The shaded region excludes all biseparable mixtures. On the straight boundary, mixtures of products still suffice.',x=355,w=193,size=9.8,lead=13.1,bottom=410)
    p.h(462,'Two strong bonds and one weak bridge')
    p.para(486,'The number q is 0.75 plus the mean spin dot product inside AB and CD. The number a is minus the spin dot product across BC. For q up to 1/6 and nonnegative a, genuine weight is necessary exactly when a exceeds 2t q. Here t is the positive root of 32t³ − 4t² − 8t − 1 = 0.',bottom=542)
    p.eq(559,'Design point     q at most 0.013     |     a at least 0.045     |     16.50% required',
         'The dot is the least favorable allowed pair of values. The exact minimum is 1609 / 9750.')
    p.para(645,'The proof constructs states that attain the minimum over these local data. A longer chain with overlapping quartets imposes further compatibility conditions. Three complete spin channels with common gain can supply the two numbers.',bottom=705)
    p.sources(('Weight proof',doc('quartet')),('Test input',BASE+'examples/bridge.json'),('Prior energy tests','https://arxiv.org/abs/1206.4928'),('Interactive test','https://nazeeh111.github.io/quantum-ruler/#quartet'))


def dimer_change(p):
    p.start('Copper nitrate   /   Conditional prediction','Temperature   /   Zero field','A four-spin state changes on warming')
    p.para(150,'Choose two consecutive dimers and ask about their reduced state. Three exchange hypotheses give a positive four-spin lower bound at 0.30 K. A separate proof establishes separability across the cut between dimers at 7 K.',bottom=193)
    p.rect(L,211,FULL,131,INK)
    for j,(temp,caption,col) in enumerate([('0.30 K','Genuine four-spin state','#e6e6e6'),('7 K','Separable across the cut','#ffffff')]):
        u=64+j*261
        p.tx(u,234,temp,11.6,BOLD,col)
        if j:
            p.ln(u+106,243,u+106,302,col,1)
        else:
            p.ln(u+11,251,u+201,251,col,1.7)
            for a in (11,201):p.ln(u+a,251,u+a,259,col,1.7)
        for a in (11,145):
            p.ln(u+a,276,u+a+56,276,'#9a9a9a',2)
        for k,off in enumerate((11,67,145,201)):
            p.dot(u+off,276,7,col)
            p.tx(u+off,300,'ABCD'[k],8.9,BOLD,SNOW,'center')
        p.tx(u,324,caption,10.3,BOLD,SNOW)
    rows=[]
    for k,profile in enumerate(R['bridges']['models'].values()):
        cold=profile[3]['low_temperature']
        hot=profile[10]['high_temperature']
        rows.append([('Dispersion','Narrow bandwidth','Effective chain')[k],pct(cold['four_spin_weight_lower'],2),
                     cold['mean_triplet_upper'],hot['two_dimer_cost_upper']])
    p.table(367,['Model','Cold weight floor','Triplet ceiling','Separation cost, hot'],rows,
            [136,139,109,136],ht=24,emphasis=0,fs=9.7)
    p.h(494,'The cold state can hide from every cross pair')
    p.para(518,'With equivalent dimers and spin rotation symmetry, each of the four pairs across the cut is separable at 0.30 K. The joint four-spin state still needs genuine entanglement. Without equivalence, the four-spin prediction concerns the exchange-weighted mean.',bottom=578)
    p.h(604,'A direct proof of separability at 7 K')
    p.para(628,'After a local filter, a convergent expansion charges the nonidentity terms against an identity contribution. A total cost at most one gives a separable decomposition between dimers. This brackets a change in the model, without locating a critical temperature or proving a bulk phase transition.',bottom=695)
    p.sources(('Expansion and cold bounds',doc('bridges')),('Exchange boxes',BASE+'quantum_ruler/data/bridges.json'),('Local checks',BASE+'tools/bridge_bounds.py'),('Atlas','https://nazeeh111.github.io/quantum-ruler/#bridges'))


def energy_audit(p):
    p.start('Copper nitrate   /   Consistency','Published estimate   /   Conditional transfer','When an energy estimate conflicts')
    p.para(150,'A 270 mK magnetic work integral led to a reported energy estimate of −0.174 ± 0.004 meV per spin. Treat the upper end, −0.170, as a hard ceiling for a consistency test. This transfer requires a correct reference for the fully polarized exchange energy.',bottom=196)
    p.rect(L,216,FULL,172,LIGHT)
    x=lambda v:211+321*(v+.175)/.009
    floor=-.170
    p.tx(63,237,'FREE ENERGY PER SPIN AT 270 mK    /    meV',8.8,BOLD,BLUE)
    for v in (-.175,-.173,-.171,-.169,-.167):
        p.tx(x(v),372,('%.3f'%v).replace('-','−'),8.7,REG,GRAY,'center')
        p.ln(x(v),254,x(v),352,GRID,.6)
    for j,rows in enumerate(R['bridges']['audit'].values()):
        b=rows[0]['isothermal_interpretation']
        y=270+34*j
        val=float(b['floor_meV_per_spin'])
        color=COPPER if val>floor else SEA
        p.tx(63,y+3.3,['Dispersion','Narrow bandwidth','Effective chain'][j],10,BOLD,INK)
        p.ln(x(floor),y,x(val),y,color,5.5)
        p.dot(x(val),y,4.1,color)
    p.ln(x(floor),249,x(floor),353,INK,1.35)
    p.tx(x(floor)+6,256,'Ceiling',8.7,BOLD,INK)
    p.para(411,'Dots mark rigorous lower floors. A dot right of the ceiling means the proposed bounds are incompatible. A dot on the left leaves agreement possible.',size=10.3,lead=14.5,col=GRAY,bottom=444)
    p.h(480,'Which input needs checking?')
    p.para(504,'An isothermal integral with the correct reference bounds the free energy from above. For the dispersion hypothesis the calculated lower floor is −0.1695887481. The difference is just 0.411 microelectronvolts per spin. An upward allowance of one microelectronvolt removes this contradiction.',bottom=565)
    p.para(589,'Subtract the authors’ own polarized reference and transfer only the magnetic work. The dispersion conflict then disappears. The narrow model still misses by at least 2.3777 microelectronvolts per spin, assuming valid work bounds and transfer between samples.',bottom=644)
    p.para(676,'No entanglement conclusion uses this conflict. The thermal calculation stands on its own assumptions.',size=10.6,lead=14.2,col=SEA,font=BOLD,bottom=703)
    src=S['bridges']
    p.sources(('Work estimate',src[0]),('Proton resonance',src[1]),('First fit',src[2]),('Second fit',src[3]),('Consistency proof',doc('bridges')))


def magnetometry(p):
    p.start('DIMPY   /   Measurement design','Magnetometry   /   Independent legs','Weigh the pickup by magnetic field')
    p.para(149,'A differential magnetometer records how much the spins turn as the field changes. Multiply each change by its field and add. Dividing by the full change cancels one unknown gain. For an isotherm starting at zero polarization, the upper field need never fully polarize the spins.',bottom=196)
    p.rect(L,216,FULL,170,INK)
    p.tx(64,239,'SYNTHETIC DESIGN     /     0.48 K     /     PICKUP MASS BY FIELD INTERVAL',8.6,BOLD,'#d0d0d0')
    data=json.loads((ROOT/'examples/sweep.json').read_text())
    x=lambda field:67+11.8*field
    for row in data['bins']:
        a,b=map(float,row['field_T'])
        density=sum(map(float,row['positive']))/2/(b-a)
        p.rect(x(a)+1,341-density*1.45,x(b)-x(a)-2,density*1.45,'#b2b2b2')
    for h in (0,6,12,18,24,30,36,40):
        p.tx(x(h),360,str(h),8.8,REG,SNOW,'center')
    p.tx(551,360,'T',8.8,BOLD,SNOW,'right')
    p.ln(x(19),250,x(19),346,'#d6d6d6',1.7)
    p.tx(x(19)-6,264,'Center near 19 T',9.5,BOLD,'#d6d6d6','right')
    p.tx(64,378,'Bar area is proportional to the midpoint pickup mass. The calculation uses interval limits.',8.9,REG,SNOW)
    p.h(416,'Center required to rule out independent legs')
    rows=[]
    for row in R['magnetometry']['design'][1:5]:
        a=row['targets']['1']
        z=a['centroid_T_above']
        rows.append([row['temperature_cap_K']+' K',a['must_exceed'],z['esr_g'],z['alternate_magnetization_g']])
    p.table(432,['Temperature','Work fraction','Resonance (T)','Magnetic fit (T)'],rows,[125,133,131,131],fs=10,ht=22,emphasis=3)
    p.para(570,'Strict thresholds use ideal exchange and two reported conversions for the a axis. The 1.5 K threshold moves by about 0.40 T. The scale is the sum of two leg exchanges and one rung exchange divided by the Zeeman coefficient.',bottom=629)
    p.para(650,'The published 1.5 K pulse reached 52 T. Its 30(1) T critical field alone does not establish the center or the thermal history. A direct DIMPY result remains open.',font=BOLD,col=SEA,size=10.5,lead=14.6,bottom=702)
    src=S['magnetometry']
    p.sources(('Pulse data',src[0]),('Resonance',src[2]),('Exchange',src[3]),('Work bound',doc('sweep')),('Design input',BASE+'examples/sweep.json'))


def trajectory(p):
    p.start('DIMPY   /   Measurement design','A control against false positives   /   Product spins','Keep the pulse in time order')
    p.para(149,'The same magnetic field can correspond to different states in one pulse. For a dynamic experiment, use the work between each chosen time and the high-field endpoint. Record signed variations, their field moments, and bounds on heat and omitted interactions for that interval.',bottom=194)
    p.rect(L,210,FULL,165,LIGHT)
    p.tx(63,231,'ONE PULSE    /    THREE VISITS TO 20 T    /    SCHEMATIC FIELD PATH',8.7,BOLD,BLUE)
    xs=(70,157,227,302,370,440,543)
    ys=(331,287,260,287,313,287,248)
    p.ln(68,287,546,287,'#b6b6b6',.8)
    for j in range(1,len(xs)):
        p.ln(xs[j-1],ys[j-1],xs[j],ys[j],BLUE,2)
    for j,tag in enumerate(('0 T','1','21 T','2','19.9 T','3','40 T')):
        c=COPPER if j in (1,3,5) else BLUE
        p.dot(xs[j],ys[j],4.1,c)
        dy=17 if j in (0,1,4,5,6) else -11
        p.tx(xs[j],ys[j]+dy,tag,9.5,BOLD,c,'center')
    p.tx(64,365,'All spins stay aligned. The path reverses briefly between the first and third crossings.',9.3,REG,GRAY)
    p.h(405,'A wrong integral can manufacture entanglement')
    p.para(429,'Selecting every increment above 20 T gives a normalized work of 0.623, enough for a false exclusion. Chronological integration gives signed work of −0.215, −18.905 and 0 tesla in polarization units at the three visits. All three correct answers stay open.',bottom=480)
    p.h(509,'A separate equilibrium design')
    p.para(533,'On the preceding page’s synthetic isotherm, use an exchange field cap of 30.05 T and an energy allowance of 0.002 meV per spin. The result at each field is a lower bound on a shared block in every product decomposition.',bottom=585)
    results=json.loads((ROOT/'reports/sweep.json').read_text())['results']
    for i,r in enumerate(results[:4]):
        x=L+130*i
        p.rect(x,603,125,57,TINT if i<3 else LIGHT)
        p.tx(x+10,621,r['field_T']+' T',9.3,BOLD,GRAY)
        length=r['rectangle_columns']
        p.tx(x+10,646,(str(length)+(' rung' if length==1 else ' rungs')) if length else 'Open',14.2,BOLD,SEA if i<3 else BLUE)
    p.para(685,'Discard the mean field within each bin and even zero field becomes unresolved.',size=10.5,col=GRAY,bottom=703)
    p.sources(('Trajectory proof',doc('sweep')),('Three-crossing test',BASE+'examples/pulse.json'),('Design result',BASE+'reports/sweep.json'),('Checks',BASE+'tests/test_sweep.py'))


def echo_curve(p):
    from math import cos, sin, pi
    e=R['echo']
    p.start('Diamond   /   Room temperature','Raw photon counters   /   Single electron axis','One curve, two opposite answers')
    p.para(149,'An archived phase scan addresses one electron and one carbon nucleus. A separable mixture and a maximally entangled pure state give identical predictions for every phase of an ideal controlled decoder. Both pass the count checks.',bottom=195)
    p.rect(L,211,FULL,225,SNOW)
    x=lambda j:96+j*18.6
    y=lambda n:394-(n-5300)*.066
    p.tx(62,230,'MEASURED PHOTONS PER 100,000 EXPOSURES',8.8,BOLD,BLUE)
    for f in (5400,6000,6600,7200):
        p.ln(x(0),y(f),x(24),y(f))
        p.tx(87,y(f)+3,str(f),8.8,REG,GRAY,'right')
    for j in range(0,25,4):
        p.tx(x(j),409,str(2*j),8.5,REG,GRAY,'center')
    p.tx(317,426,'Nuclear pulse repeats',9.1,BOLD,GRAY,'center')
    for j,line in enumerate(e['lines'][2:]):
        a,b=line['window']
        s=100000/line['exposures']
        p.ln(x(j),y(s*a),x(j),y(s*b),'#969696',1)
    for k in range(241):
        t=pi*k/40
        u,v=x(k/10),y(6498-673*cos(t)-76*sin(t))
        if k:p.ln(oldx,oldy,u,v,BLUE,1.55)
        oldx,oldy=u,v
    for j,line in enumerate(e['lines'][2:]):
        p.dot(x(j),y(line['photons']*100000/line['exposures']),3.1,COPPER)
    p.para(458,'Dots show observed rates. Bars use simultaneous Poisson bands for the pooled lines. The shared curve fits every point within 1.56 Poisson standard deviations.',size=10.2,lead=14,col=GRAY,bottom=500)
    p.h(531,'The blind spot is in the measurement')
    p.para(554,'One electron analysis axis is insensitive to the difference between certain coherent superpositions and random choices of the same two products. Even their one-spin states can match. Counting longer with the same settings cannot separate those alternatives.',bottom=609)
    p.para(633,'The file records 174,549 photons. Three missing end intervals reduce the exposure for the last setting. This test concerns one readout family. The full state-preparation and gate-calibration evidence of the original work requires a separate analysis.',bottom=702)
    p.sources(('Detector record',S['echo'][0]),('Paper',S['echo'][2]),('Acquisition check',BASE+'reports/acquisition.json'),('Two states',doc('echo')),('Phase test',doc('tags')))


def echo_protocol(p):
    p.start('Diamond   /   Experimental design','Named spins   /   Proposed control','Change the axis, keep the target')
    p.para(149,'Repeat the same nuclear rotation zero to four times on copies of the same input. Then apply a fixed decoder controlled by the electron. Read the electron along alternating transverse axes. The angle of the nuclear rotation can be unknown.',bottom=193)
    p.rect(L,210,FULL,135,INK)
    p.tx(64,233,'FIVE SETTINGS     /     REPEAT COUNT AND ELECTRON AXIS',8.7,BOLD,'#b8b8b8')
    for i in range(5):
        x=97+104*i
        c='#ffffff' if i%2 else '#e6e6e6'
        p.tx(x,262,str(i)+' repeats' if i!=1 else '1 repeat',9.7,REG,SNOW,'center')
        p.dot(x,300,19,c)
        p.tx(x,305,'XY'[i%2],14.1,BOLD,INK,'center')
    p.h(378,'Two differences expose one shared factor')
    p.para(402,'C compares the middle X reading with the mean of the two outer readings, then divides the difference by two. S is half the difference of the Y readings. If their absolute values sum to more than one, the spins must share a factor in some components of every pure ensemble.',bottom=460)
    p.eq(472,'Joined weight at least    |C| + |S| − 1 − 2 × score bias',
         'The factor can also contain unobserved spins. Pair entanglement after tracing them out is a separate test.')
    p.para(556,'The archived first-axis contrast is about 0.627. In a stable repeat of that longer scan, add the other axis at 20 and 28 physical pulses. Its long sequence accumulates twelve times the worst-case per-use bias of the short filter. A small coherent error can mimic a positive result.',bottom=617)
    p.h(641,'Several sites at once')
    p.para(664,'For each chosen nucleus draw three independent bits. They set a pulse count and a phase for the final readout. Local addressing must be independently checked. A pulse on the wrong site can give the maximum score for an entirely different pair.',size=10.5,lead=14.3,bottom=710)
    p.sources(('Filter proof',doc('tags')),('Five settings',BASE+'examples/five.json'),('Error control',BASE+'examples/long-echo.json'),('Sampling',BASE+'examples/tags.json'),('Tests',BASE+'tests/test_echo.py'))


def nitrogen(p):
    docu=R['isotope']
    wide=docu['profiles']['wide']
    regs=wide['registers']
    p.start('Diamond   /   Nitrogen and five carbons','Measured frequencies   /   Conditional inference','How much does one more nucleus tell us?')
    p.para(149,'Include the nitrogen at the defect. Five of its couplings were measured in both electron projections. Combining them with 108 carbon pairs leaves 176 possible six-site placements under the wider limits. Each comes with a full assignment.',bottom=199)
    p.tx(46,224,'FOUR NUCLEI    /    FIVE QUBITS',9.4,BOLD,GRAY)
    p.tx(318,224,'SIX NUCLEI    /    SEVEN QUBITS',9.4,BOLD,GRAY)
    for x,index in [(169,0),(442,2)]:
        r=regs[index]
        pts=wide['examples'][str(r['width']['example'])][:r['qubits']-1]
        width=slab_figure(p,x,pts,['C5','C2','C6','N','C1','C3'][:len(pts)])
        if abs(width-float(r['width']['lower_nm']))>1.1e-8:
            raise ArithmeticError('wrong nuclear placement in sketch')
    p.para(383,'A thinnest placement for each preparation, viewed along the slab. N is nitrogen. The electron enters the state test but has no assigned point. Positions use a minimum step of 0.0891 nm. The dots exaggerate nuclear size.',size=9.8,lead=13.8,col=GRAY,bottom=417)
    p.table(433,['Qubits','Nuclei','Width in nm','Diameter in nm','Genuine weight'],
        [[str(r['qubits']),str(len(r['sites'])),r['width']['lower_nm'],r['diameter']['lower_nm'],pct(r['genuine_weight_lower'])] for r in regs],
        [75,62,120,135,128],ht=24,emphasis=2)
    p.h(565,'All three columns of bounds are lower limits')
    p.para(590,'The five-qubit preparation has the largest overlap floor, 0.782. Yet its thinnest nuclear arrangement is just over one picometre thick. A half-picometre error per site nearly erases that guarantee. The seven-qubit geometry tolerates much larger shifts.',bottom=640)
    p.para(664,'Use twice each quoted fidelity error plus 0.01. The spatial test needs the stated dipole model, lattice and shift budgets. Every genuinely entangled component covers all sites. Discarding helpers may destroy that entanglement.',size=10.1,lead=14.4,col=GRAY,bottom=708)
    p.sources(('State data',S['diamond'][0]),('Imaging data',S['diamond'][3]),('Proof',doc('isotope')),
              ('All placements',BASE+'quantum_ruler/data/isotope_proof.json'),('Rotate the slab','https://nazeeh111.github.io/quantum-ruler/#nuclei'))


def withheld(p):
    r=R['isotope']
    p.start('Diamond   /   Calibration','A prediction with a reading removed','The missing contact predicts a gap')
    p.para(149,'Withhold the coupling between nitrogen and carbon 9. Search again using the remaining 112 pair readings, allowing wider rounding. The 349 possible tuples predict just six separate bands for the ideal magnitude.',bottom=196)
    p.rect(L,209,FULL,184,INK)
    p.tx(64,232,'NITROGEN TO IMAGING CARBON 9     /     IDEAL COUPLING IN Hz',8.6,BOLD,'#b8b8b8')
    sx=lambda v:67+119*v
    for j in range(9):
        v=j/2
        p.ln(sx(v),248,sx(v),358,'#4c4c4c',.6)
        p.tx(sx(v),377,f'{v:g}',9,REG,SNOW,'center')
    for item in r['omit_predictions']['9']:
        a,b=map(float,item['bands'][0]['outer_Hz'])
        p.ln(sx(a),270,sx(b),270,'#e6e6e6',13)
    p.tx(67,293,'Five bands below 0.987',9.7,REG,SNOW)
    p.tx(546,293,'3.617 to 3.688',9.7,REG,SNOW,'right')
    p.ln(sx(1),312,sx(3.60),312,'#a5a5a5',1.4)
    for v in [1,3.60]:p.ln(sx(v),306,sx(v),318,'#a5a5a5',1.4)
    p.tx(sx(2.3),303,'A decisive interval',9.6,BOLD,'#a5a5a5','center')
    p.dot(sx(3.24),341,4.5,'#a5a5a5')
    p.tx(sx(3.24)-11,345,'Printed center   3.24',9.5,BOLD,'#a5a5a5','right')
    p.h(424,'A narrow repeat could challenge the model')
    p.para(448,'If a trusted repeat gives an ideal interval wholly between 1 and 3.60 Hz, no placement satisfies the remaining assumptions. The two electron projections, 3.25(2) and 3.24(3) Hz, may share a systematic shift. Their agreement alone cannot validate this calibration.',bottom=498)
    p.eq(514,'Minimum extra allowance for nitrogen    >    0.253255 Hz',
         'Required in addition to twice the printed error, 1.5% of the center and 1.5 final digits.')
    p.h(604,'How the carbon-only exception disappears')
    p.para(628,'Keep the 108 carbon readings plus nitrogen contacts to 6 and 9. Even one arbitrary pair error cannot restore a five-carbon plane. The eight flat placements on page 14 all fail. The 21 nitrogen positions allowed by contact 6 miss the band for contact 9.',bottom=676)
    p.para(695,'The one-error result concerns coplanarity only. Correlated shifts may spoil several readings together.',size=10,col=GRAY,bottom=711)
    p.sources(('Error budget',doc('isotope')),('Counterexamples',BASE+'quantum_ruler/data/withheld.json'),
              ('Repeat test','https://nazeeh111.github.io/quantum-ruler/#nitrogen'),('Search code',BASE+'tools/withheld.py'))


def signed_field(p):
    d=R['gradient']
    p.start('Diamond   /   Field response','Proposed test   /   Pattern known at preparation','Can four nuclei guess a hidden sign?')
    p.para(149,'Choose which two nuclei receive the opposite phase to the other two. Prepare the probe. Only then draw a secret fair sign for the field. Apply the phases once and commit a guess. Keep the electron idle during exposure.',bottom=197)
    p.rect(L,208,FULL,199,LIGHT)
    p.tx(62,230,'GUARANTEED SUCCESS    /    IDEAL EXPOSURE',8.6,BOLD,BLUE)
    x=lambda j:94+439*j/74
    y=lambda v:370-115*(v-.50)/.36
    for v in [.5,.6,.7,.8]:
        p.tx(84,y(v)+3,f'{v*100:.0f}%',9.2,REG,GRAY,'right')
        p.ln(94,y(v),533,y(v))
    for j in [0,24,49,74]:
        p.tx(x(j),387,f'{(j+1)/100:.2f}',8.9,REG,GRAY,'center')
    p.tx(305,400,'Phase separation per site, radians',8.6,REG,GRAY,'center')
    p.ln(x(28),249,x(28),370,GRAY,.7)
    p.tx(x(28),244,'0.29',9.1,BOLD,INK,'center')
    for key,col,start,lab in [('product_cap',COPPER,426,'Product cap'),('success_floor',BLUE,307,'Probe floor')]:
        p.ln(start,227,start+15,227,col,1.9)
        p.tx(start+21,230,lab,9,BOLD,col)
        pts=[(x(j),y(float(z[key]))) for j,z in enumerate(d['grid'][0]['rows'])]
        for a,b in zip(pts,pts[1:]):p.ln(*a,*b,col,1.8)
        p.dot(*pts[28],2.8,col)
    p.h(437,'From an overlap to a performance guarantee')
    p.para(462,'Suppose the five-qubit GHZ overlap is at least 0.782 at exposure. A randomized local parity readout then guarantees at least 65.45% success at 0.29 radians. Independent sensors with arbitrary local memories and a joint measurement can reach at most 64.23%.',bottom=512)
    p.eq(530,'Ideal advantage for some separation    if and only if    overlap floor > 0.75',
         'This is the worst-case guarantee for the fixed basis and flips, one specified pattern at a time.')
    plan=d['grid'][1]['plan']
    p.para(618,f'With a phase separation error of 0.002 rad, net offset of 0.004 rad and separate channel and score errors of 0.001, plan {plan["shots_each"]:,} trials per pattern. The three-batch design allows a 1% family decision risk and 5% miss risk, conditional on independent trials and the calibrated parity model.',bottom=671)
    p.para(695,'No field score was reported. The gyromagnetic responses must be equalized and any sign leaks bounded.',size=9.9,col=GRAY,bottom=711)
    p.sources(('Known pattern',doc('gradient')),('Design tool','https://nazeeh111.github.io/quantum-ruler/#gradient'),
              ('Input',BASE+'examples/challenge.json'),('Quantum check',BASE+'tests/test_gradient.py'))


def hidden_pattern(p):
    p.start('Diamond   /   Experimental design','Proposed test   /   Pattern hidden at preparation','Can every split be ruled out by a score?')
    p.para(149,'Choose both the pairing and the sign after preparing the four sites. Reveal only the pairing after the pulse. A score can now require a single factor containing all four sites, even with completely unrestricted final readout.',bottom=195)
    p.rect(L,207,FULL,134,INK)
    p.tx(64,229,'THREE EQUALLY LIKELY PAIRINGS    /    ONE RANDOM SIGN',8.5,BOLD,'#b8b8b8')
    for j,pat in enumerate(['++--','+-+-','+--+']):
        x=69+167*j
        for k,(s,name) in enumerate(zip(pat,['C6','N','C1','C3'])):
            xx=x+36*k
            p.dot(xx,267,12,'#e6e6e6' if s=='+' else '#a5a5a5')
            p.tx(xx,271,'+' if s=='+' else '−',13,BOLD,INK,'center')
            p.tx(xx,297,name,9.2,REG,SNOW,'center')
    p.tx(64,323,'The secret sign either preserves or reverses all four phase shifts.',10.3,REG,'#e0e0e0')
    p.table(361,['Probe class','Best ideal score','An attaining state'],
        [['Four separate blocks','74.9735%','Equatorial product'],
         ['Any split, even changing','76.7500%','One spin plus three'],
         ['All inputs','78.0242%','Dicke, two excitations']],
        [220,126,174],ht=25,emphasis=1)
    p.para(480,'Scores are rounded up at a phase separation of twice arctan(3/11). The final row is achievable with adaptive local measurements. It requires a different input from the published GHZ state.',size=10,lead=14,col=GRAY,bottom=512)
    p.h(539,'A planned outcome, with an exact rejection rule')
    sample=json.loads((ROOT/'reports'/'blind.json').read_text())
    p.para(562,f'At a uniform channel distance of 0.001 and 1% risk, {sample["wins_to_exclude_biseparable"]:,} to {sample["wins_inconsistent_from"]-1:,} correct signs in 800,000 trials would rule out all splits. More wins would contradict the model. With the proposed 618,400 wins at least 22.00% of the ensemble must join all four sites.',bottom=614)
    p.para(643,'The sites C6, N, C1 and C3 minimize the worst required slope in the wide placement test. Their slab must be at least 0.2439 nm thick. Connecting them to a future score also requires verified identities. A correlated classical record at readout can invalidate a claim about the four qubits alone.',size=10.3,lead=14.7,col=GRAY,bottom=705)
    p.sources(('Proof and protocol',doc('blind')),('Test a score','https://nazeeh111.github.io/quantum-ruler/#blind'),
              ('Verifier',BASE+'quantum_ruler/blind.py'),('Local measurements',BASE+'tests/test_blind.py'))


def ge_square(p,x,y,r,active):
    points=[(x-r,y-r),(x+r,y-r),(x+r,y+r),(x-r,y+r)]
    for a,b,t in ((0,2,'d'),(1,3,'d'),(0,1,'h'),(3,2,'h'),(1,2,'v'),(0,3,'v')):
        if t in active:
            p.ln(*points[a],*points[b],BLUE,2.6)
        else:
            p.c.setDash(3,4)
            p.ln(*points[a],*points[b],GRID,1.0)
            p.c.setDash()
    for i,(u,v) in enumerate(points):
        p.dot(u,v,9.5,INK)
        p.tx(u,v+3.4,str(i+1),9,BOLD,SNOW,'center')


def ge_input(p):
    g=R['germanium']
    p.start('Germanium   /   Four hole spins','Printed probabilities   /   Conditional reanalysis','How much must all four share?')
    p.para(149,'A square of four quantum dots offers two ways to test all four sites. One shot asks whether both horizontal pairs read singlet. Another copy is measured vertically. Inferring joint four-spin structure requires a common input before readout.',bottom=194)
    p.rect(L,210,FULL,160,SNOW)
    for i,(name,code,mean) in enumerate(zip(['Horizontal','Vertical'],['h','v'],g['source']['preparations'][0]['values'])):
        x=169+267*i
        p.tx(x,231,name.upper()+'    /    '+mean+'    REPORTED MEAN',8.4,BOLD,BLUE,'center')
        ge_square(p,x,300,43,code)
    p.para(393,'Horizontal start, roughly 140 ns ramp at 1 mT. The means use the pair labels from the figure caption. A line of the supplement uses overlapping indices. The assignment must be checked.',size=10.2,lead=14.4,col=GRAY,bottom=428)
    rows=[]
    for j in [0,4,10]:
        row=g['grid'][j]
        rows.append([f'{float(Q(row["error"])):.2f}']+[pct(t['weight_lower'],2) for t in row['from-x']['profiles']])
    p.table(445,['Error per mean','Four joined','Rank 3 or more','Both full, third 3 or more'],rows,[119,101,128,172],emphasis=1)
    p.h(575,'Each column counts a different requirement')
    p.para(598,'For a pure component, rank counts the independent terms needed across a cut. The middle rank condition applies to every split into two pairs. The last asks for rank four across the row and column cuts at once and at least three across the diagonals.',bottom=644)
    p.para(666,'Each percentage is a lower bound in every pure-state decomposition. The error must include statistics, readout, calibration and transfer. No simultaneous bound was established by the printed means alone.',size=10.25,lead=14.1,col=GRAY,bottom=710)
    p.sources(('Wang et al.',S['germanium'][0]),('Supplement S7 and S9',S['germanium'][1]),('Assumptions',doc('valence')),('Weight proof',doc('cover')),('Example',BASE+'reports/cover.json'))


def ge_order(p):
    a=R['pair_order']['inputs']['from-x']
    p.start('Germanium   /   Individual pairs','Two settings   /   Sharp worst case','A ceiling on the unmeasured pairs')
    p.para(149,'Discard two spins and ask how entangled the remaining two can be. The horizontal and vertical rates constrain the two diagonals even though neither diagonal was measured. Concurrence runs from zero for separable pairs to one for maximally entangled pairs.',bottom=194)
    p.rect(L,211,FULL,226,LIGHT)
    sx=lambda e:88+446*e/.08
    sy=lambda c:396-142*c/.5
    for i in range(6):
        t=i/10
        p.ln(88,sy(t),534,sy(t))
        p.tx(79,sy(t)+3,f'{t:.1f}',8.9,REG,GRAY,'right')
    for i in range(0,9,2):
        p.tx(sx(i/100),411,str(i),8.6,REG,GRAY,'center')
    p.tx(310,427,'Total error per mean, percentage points',9.0,REG,GRAY,'center')
    p.tx(63,232,'CONCURRENCE',8.6,BOLD,GRAY)
    for co,field,lab,k in [(BLUE,'vertical_lower_each','Weakest side floor',223),(COPPER,'diagonal_upper_each','Diagonal ceiling',385)]:
        p.ln(k,229,k+15,229,co,1.9)
        p.tx(k+21,232,lab,9.3,BOLD,co)
        line=[(sx(i/200),sy(float(row[field]))) for i,row in enumerate(a['grid'][:17])]
        for x,y in zip(line,line[1:]):
            p.ln(*x,*y,co,1.9)
        p.dot(*line[6],3.2,co)
    edge=float(a['debit_boundary']['sufficient'])
    p.c.setDash(3,3)
    p.ln(sx(edge),252,sx(edge),396,GRAY,.8)
    p.c.setDash()
    p.tx(sx(edge)+5,266,'3.6853 points',9.3,BOLD,INK)
    p.h(470,'When every side must beat both diagonals')
    p.para(494,'Subtract 0.03 from each reported mean. Every horizontal pair then has concurrence at least 0.50. Every vertical pair has at least 0.26. Neither diagonal can exceed 0.21401. A single state attains all six extremes at once.',bottom=545)
    p.eq(561,'Equal probability floors force a strict order when both exceed 2/3',
         'Unequal floors have a different threshold. Check the signs before comparing rational squares.')
    p.para(647,'These conclusions require one common input. Each detector can use its own maximally entangled pair target. The proof controls nonunitary local filters as well as rotations. An upper limit on one Bell overlap alone would not bound concurrence.',size=10.5,lead=14.8,bottom=705)
    p.sources(('Proof and attaining states',doc('order')),('Matrix checks',BASE+'tests/test_order.py'),('Vary the error','https://nazeeh111.github.io/quantum-ruler/#germanium'))


def ge_drift(p):
    g=R['germanium']['grid'][10]
    p.start('Germanium   /   Drift','Two preparation programs   /   Transfer sensitivity','If the two readouts change the input')
    p.para(149,'Different analyzer sequences need not see the same state. In fact, two mixtures of dimer products can reproduce 0.78 and 0.66 separately, with no genuine four-spin entanglement in either. How closely must the preparations agree?',bottom=194)
    p.eq(214,'Minimum distance for two split states    =    2 (p + q − 1.25) / √3',
         'Clip negative results at zero. The two floors p and q refer to matching tests in consistent local spin axes.')
    p.para(299,'Trace distance ranges from zero to one. It is the largest probability difference a measurement can reveal. With floors 0.76 and 0.64, two split states need distance at least 0.17320. An independently validated cap of 0.10 would force at least 20% genuine weight on each input separately and 25.35% on their equal mixture.',bottom=358)
    p.h(397,'One comparison survives arbitrary preparation changes')
    p.para(422,'Choose a readout direction fairly. From its input pick a random pair in that direction, align its spin axes, rotate both spins together at random and forget the labels. Compare that output with the one from an exchange pulse on 23. Allow 0.05 error on each reported mean.',bottom=476)
    rows=[]
    for name,k in [('Horizontal start','from-x'),('Vertical start','from-y')]:
        v=g[k]['separate']
        rows.append([name,v['before']['concurrence'][0][:4],v['after']['concurrence'][1][:4],v['decrease_lower'][:4]])
    p.table(493,['Ramp preparation','Ramp floor','Pulse ceiling','Decrease at least'],rows,[165,105,116,134],emphasis=0)
    p.para(598,'The pulse means are about 0.13 and 0.21. Either ramp would give a more entangled randomized output. This comparison allows the horizontal and vertical measurements to involve different inputs. It still requires reliable joint probabilities.',bottom=647)
    p.para(676,'The operation defines a mathematical output state. The experiment did not collect that output or establish the assumed errors. No monotonic loss in the original four-spin state follows.',size=10.2,lead=14.2,col=GRAY,bottom=709)
    p.sources(('Separate preparations',doc('valence')),('Worked transfer',BASE+'examples/transfer.json'),('Twirl by orientation',doc('routing')),('Pulse means',S['germanium'][1]))


def ge_run(p):
    design=R['order_plan']
    out=json.loads((ROOT/'reports/order-counts.json').read_text())
    if out['trials']!=design['trials'] or not design['optimality_proven_across_slopes']:
        raise ArithmeticError('wrong batch plan')
    p.start('Germanium   /   New experiment','Three batches   /   Proposed counts','A test for a complete reversal')
    p.para(149,'Use two initial coincidence tests and one later test of the diagonals. A corrected later diagonal probability above 0.75 forces both diagonals to be more entangled than any side. A new preparation is needed to test this prospect.',bottom=194)
    p.rect(L,211,FULL,155,SNOW)
    for x,name,edges in [(176,'INITIAL    /    SIDES LEAD','hv'),(437,'LATER    /    DIAGONALS LEAD','d')]:
        p.tx(x,232,name,8.8,BOLD,BLUE,'center')
        ge_square(p,x,299,43,edges)
    p.h(395,'One possible allocation of 20,418 independent trials')
    rows=[[name,f"{float(Q(design['target_detected'][i])):.2f}",f'{out["trials"][i]:,}',f'{out["joint"][i]:,}'] for i,name in enumerate(['Initial horizontal','Initial vertical','Later diagonal'])]
    p.table(415,['Readout','Rate target','Fixed trials','Example hits'],rows,[165,107,120,128],emphasis=2)
    p.para(541,'All counts are illustrative. Set the joint false positive limit to 0.01, the effect error to 0.003 and the probability drift to 0.005. At the target detected rates, the chance of missing the reversal is at most 5%. The false claim risk for this single decision is at most 1%.',bottom=596)
    p.para(626,'Five inequalities must pass together. A further check can withhold the claim if the initial rates conflict. The trial total minimizes the specified sufficient conditions across all slopes of this test. Three equal batches at the chosen slope would require 2,169 more trials. Freeze the plan before acquisition and establish the calibration separately.',bottom=699)
    p.sources(('Count plan and proof',doc('shots')),('Trial input',BASE+'examples/order-counts.json'),('Decision code',BASE+'quantum_ruler/order_counts.py'),('Test counts','https://nazeeh111.github.io/quantum-ruler/#shots'))


def cycles(p):
    from math import cos,sin,pi
    p.start('Theory   /   Two complete matchings','Beyond four spins   /   Proposed tests','Two ways to pair an entire ring')
    p.para(149,'Pair all sites in two different ways so that the alternating bonds form one cycle. Each measurement asks if every pair in that setting passed on a single copy. The two probabilities can suffice to exclude every mixture of split states, even if the split changes each time.',bottom=196)
    p.rect(L,211,FULL,194,INK)
    for j,m in enumerate((2,4,6)):
        x=136+170*j
        pts=[(x+59*sin((2*i+1)*pi/(2*m)),305-59*cos((2*i+1)*pi/(2*m))) for i in range(2*m)]
        for i,pt in enumerate(pts):
            p.ln(*pt,*pts[(i+1)%(2*m)],'#e6e6e6' if not i%2 else '#a5a5a5',2.5)
        for pt in pts:
            p.dot(*pt,5.3,SNOW)
        p.tx(x,386,str(2*m)+' spins',9.7,BOLD,SNOW,'center')
    p.tx(64,232,'ONE CLOSED CYCLE     /     TWO MEASUREMENT SETTINGS',8.6,BOLD,'#b8b8b8')
    p.h(436,'An eight-spin target')
    p.para(460,'Two probability floors of 0.55 each would force more than 76.12% genuine eight-site weight. On a ring this size the maximum sum on any split mixture is below 1.020285. The largest sum attainable without restriction is 1.125.',bottom=512)
    p.eq(531,'Four spins    /    0.995 and 0.312 reveal what an equal sum misses',
         'The optimized test forces more than 92.63% weight with rank at least three across all pair cuts.')
    p.para(617,'The calculator searches over unequal weights. An independent arithmetic check verifies the best lower bound against a constructed mixture meeting the two floors. The sharp result requires complete matching tests on one common input. These numbers are designs and simulations.',bottom=687)
    p.sources(('Cycle proof',doc('cover')),('Eight spins',BASE+'reports/eight.json'),('Unequal weights',BASE+'reports/skew.json'),('Try a new ring','https://nazeeh111.github.io/quantum-ruler/#cycle'))



def cut_temperature(p):
    p.start('DIMPY   /   Temperature','Conditional model   /   The same cut at opposite endpoints',
            'When can the two legs be separated?')
    p.para(147,'At 70 mK a pure-state decomposition of the fitted ladder needs a group containing both spins on 193 consecutive rungs. Now ask the reverse question. Can we actually construct a description in which the two legs are separate?',bottom=195)
    p.rect(L,209,FULL,124,INK)
    for j,(x,header) in enumerate([(62,'70 mK    /    Joined group required'),(329,'46.1 K and above    /    Split allowed')]):
        p.tx(x,230,header,10.8,BOLD,SNOW)
        for i in range(13):
            xx=x+4+16.6*i
            p.ln(xx,253,xx,287,'#9f9f9f' if not j else '#595959',.7)
            for k in (0,1):
                col='#c4c4c4' if not j or not k else '#c6c6c6'
                if i<12:
                    p.ln(xx,253+34*k,xx+16.6,253+34*k,col,1.5)
                p.dot(xx,253+34*k,2.7,col)
        p.tx(x,316,['One piece of a longer rectangle','Each leg can retain correlations'][j],9.4,REG,'#dadada')
    p.h(365,'Two kinds of proof')
    p.para(387,'An energy inequality rules out all split ensembles at the cold point. The warm proof gives an explicit positive expansion into products of whole-leg states. It retains arbitrary entanglement within each leg. The same classical variable can select both leg states.',bottom=434)
    rows=R['hot_legs']['cases']
    data=[]
    for i in (2,3,6,7):
        v=rows[i]
        z=v['proof']
        data.append([str(float(Q(v['temperature_floor_K'])))+' K',up(Q(z['interval_sum_upper']),6),
            up(Q(z['marked_sum_upper']),6),'Separable' if v['status']=='leg separable' else 'Open'])
    p.table(452,['Temperature floor','Cost, limit 0.70','Ring cost, limit 1','Whole legs'],data,[140,132,132,116],25,emphasis=1)
    p.para(607,'Both costs must fit their limits. The test uses at most 1.48 meV per combined leg bond and 0.84 meV rung exchange. The 50 and 110 K background settings fall inside the warm region of this model. No measured separability or exact transition temperature follows.',bottom=673)
    p.tx(L,693,'The gap between the certified regimes remains open. Larger groups may still exist within a leg.',9.8,BOLD,SEA,maxw=FULL)
    p.sources(('Constructive proof',doc('hot-legs')),('Cold geometry',doc('geometry')),('Source study',S['dimpy'][0]),('Try temperatures','https://nazeeh111.github.io/quantum-ruler/#thermal'))


def visibility(p):
    p.start('DIMPY   /   Field','Conditional model   /   A limit on observation',
            'Entangled but almost fully polarized')
    p.para(148,'A common field along a conserved spin component acts like an invertible operation on every spin of a finite Gibbs state. It can change the weights of a decomposition drastically. It cannot join groups that were independent.',bottom=192)
    p.h(224,'A finite window avoids an infinite-filter assumption')
    p.para(246,'Reduce the strength of a hypothetical field-canceling operation gradually on both sides of a central region. The cost comes from the change in strength across neighboring bonds. An entropy inequality pays for that cost and for closing the central region.',bottom=300)
    left,end=78,532
    p.rect(L,314,FULL,124,LIGHT)
    p.tx(left,335,'Local compensation strength',9.8,BOLD,BLUE)
    p.ln(left,410,end,410,GRAY,.8)
    for j in range(51):
        x=left+(end-left)*j/50
        r=min(j/10,(50-j)/10,1)
        p.ln(x,410,x,410-53*r,BLUE if r==1 else '#b4b4b4',3.4)
    p.tx(124,427,'Ramp',8.6,BOLD,GRAY,'center')
    p.tx(305,427,'Uniform core    /    schematic',8.6,BOLD,BLUE,'center')
    p.tx(485,427,'Ramp',8.6,BOLD,GRAY,'center')
    a=R['field_windows']['cases'][2]['rows'][9]
    assert a['filtered_columns']==2542438 and a['visibility']['down_spin_upper_exponent']==80
    p.h(471,'At 70 mK and 40 T')
    p.para(493,'In a window of 2,542,438 rungs, every pure ensemble must already have positive weight joining a rectangle of 167 whole rungs. The location can vary. Yet the original window is within 5.085 times ten to the power −74 in trace distance of a polarized product.',bottom=548)
    copies='A 95% success rate requires over 4.5 × 10'
    p.eq(567,copies,'This limit holds even for collective measurements on all the copies, with equal prior odds.')
    at=L+14+fm.stringWidth(copies,BOLD,13.1)
    p.tx(at+1,584,'73',8.3,BOLD,BLUE)
    p.tx(at+14,589,'copies.',13.1,BOLD,BLUE)
    p.para(651,'The test distinguishes these two specified states. Inference from a trusted Hamiltonian can use other information. The positive-temperature proof excludes extra interactions and anisotropy. At zero temperature above saturation the polarized ground state is a product.',size=10.5,bottom=705)
    p.sources(('Field and visibility',doc('filter')),('Worked numbers',BASE+'reports/field-filter.json'),('Field calibration',doc('sweep')))


def selected_pair(p):
    p.start('Copper nitrate   /   Theory','Conditional model   /   A single reduced state',
            'One pair with an unknown exterior')
    p.para(148,'Select a strong bond and allow arbitrary interactions among all other spins. Only the terms touching this pair enter the comparison. The entire system must be in thermal equilibrium. The pair itself need not have a two-spin thermal state.',bottom=196)
    p.h(224,'What two bounds must do')
    p.para(246,'A large probability of a singlet certifies entanglement. A smaller probability can occur in an entangled pair with a different orientation. Proving separability requires an upper limit on concurrence that covers every local filter.',bottom=299)
    rows=R['pair_heat']['profiles']['dispersion']['distinct']
    p.rect(L,310,FULL,175,LIGHT)
    p.tx(62,330,'Singlet probability    /    Dispersion profile',10.1,BOLD,INK)
    y=lambda z:447-445*(z-.4)
    for t in (.4,.5,.6):
        p.tx(86,y(t)+3,str(t),8.7,REG,GRAY,'right')
        p.ln(92,y(t),547,y(t),COPPER if t==.5 else GRID,.8)
    for i,row in enumerate(rows[1:]):
        x=108+i*42
        lo,hi=[y(float(z)) for z in row['singlet']]
        color={'entangled':BLUE,'open':GRAY,'separable':SEA}[row['status']]
        p.ln(x,hi,x,lo,color,2.4)
        for v in (hi,lo):
            p.ln(x-4,v,x+4,v,color,1.2)
        p.tx(x,477,{'entangled':'E','open':'?','separable':'S'}[row['status']],7.9,BOLD,INK,'center')
        p.tx(x,465,str(float(Q(row['temperature_K'][0]))),8.4,REG,color,'center')
    p.tx(547,329,'Selected temperatures, K',8.1,REG,GRAY,'right')
    p.para(508,'E marks entanglement. A question mark is unresolved. S means the filter bound gives zero concurrence. The column spacing is categorical. Across all three profiles each covered pair is entangled at 4.19 K and separable at 5.05 K.',bottom=560)
    p.h(590,'What goes into the profile')
    p.para(612,'For these tests use strong exchange 0.440 to 0.444 meV. The largest singular values of all 3 by 3 exchange matrices contacting either endpoint sum to at most 0.162 meV per endpoint. Exterior contact sites are spin halves, with no neighbor shared by both ends. No other terms touch this pair.',bottom=687)
    p.sources(('All filter bounds',doc('pair-heat')),('Profiles',doc('bridges')),('One input',BASE+'examples/pair-heat.json'),('Explore bonds','https://nazeeh111.github.io/quantum-ruler/#pair-heat'))


def series_heat(p):
    p.start('Copper nitrate   /   Seven observations','Fit sensitivity   /   Two distinct uses of a reference',
            'Which copper bonds must change?')
    p.para(148,'The source notebook reports rescaled correlation magnitudes. Treat each as accurate within twice its listed error, use one common unknown gain and allow 0.05 K uncertainty. Keep the same physical bonds and weights. No confidence level is assigned.',bottom=197)
    p.h(222,'A thermal model for the last point only')
    d=R['temperature_series']
    case=d['results']['dispersion']['reference_only']
    p.para(245,'At 7.006 K assume a joint thermal state, 0.440 to 0.444 meV strong exchange and combined spectral diameter of at most 0.324 meV for the single-endpoint contacts of each pair. These conditions imply separability on every selected pair and a gain of at least 0.59364.',bottom=294)
    row=[]
    for i,(l,h) in enumerate(d['temperature_windows_K'][:-1]):
        row.append([f'{(float(l)+float(h))/2:.3f} K']+
                [pct(c['rows'][i]['fraction_entangled_then_separable_lower'],2) if float(c['rows'][i]['fraction_entangled_then_separable_lower']) else 'Open' for c in case[:3]])
    p.table(309,['Cold row','Common gain','10% drift','0.05 meV defect'],row,[112,133,120,155],23,emphasis=0)
    p.para(496,'The numbers are minimum sampling weights entangled at that row and separable at the last. Equal weights give fractions of bonds. The two sensitivity columns vary one assumption at a time. No cold Hamiltonian is needed.',bottom=548)
    p.h(578,'A check on the one-pair formula')
    p.para(601,'At the final point the notebook squares an expression of about −0.07392, producing 0.0054642. Its displayed formula clips at zero before squaring. Applying that rule at the fixed reported scale gives zero across the final error band. This concerns the single-pair contribution only.',bottom=675)
    p.sources(('Pinned notebook',d['sources'][0]),('Seven columns',d['sources'][1]),('Gain calculation',doc('series')),('Report',BASE+'reports/series.json'))


def scale_audit(p):
    p.start('Copper nitrate   /   Compatibility','Endpoint audit   /   A stronger model can fail',
            'Can one gain fit both ends?')
    p.para(147,'Now require the full interacting chain models at both the first and last temperatures. Take a uniform mean over all strong dimers. Each model requires a minimum scale at the cold point and sets a maximum scale at the warm one.',bottom=193)
    d=R['temperature_series']['results']
    p.rect(L,210,FULL,200,LIGHT)
    p.tx(63,232,'An incompatible interval    /    Twice each listed error',10.4,BOLD,INK)
    x=lambda z:200+335*(z-.85)/.13
    for k in range(3):
        r=list(d.values())[k]['audit'][0]
        l,h=x(float(r['warm_scale_upper'])),x(float(r['cold_scale_lower']))
        y=265+41*k
        p.tx(63,y+3,['Dispersion fit','Narrower band','Effective chain'][k],10.1,BOLD,INK)
        p.ln(200,y,l,y,SEA,3)
        p.ln(h,y,535,y,BLUE,3)
        p.ln(l,y,h,y,COPPER,.8)
        p.dot(l,y,4,SEA)
        p.dot(h,y,4,BLUE)
        p.tx(l,y-9,up(Q(r['warm_scale_upper']),4),8.8,BOLD,SEA,'right')
        p.tx(h,y-9,down(Q(r['cold_scale_lower']),4),8.8,BOLD,BLUE)
    for v in [.85,.88,.91,.94,.97]:
        p.tx(x(v),375,f'{v:.2f}',9.1,REG,GRAY,'center')
    p.tx(63,395,'The warm ceiling limits the left interval. The cold floor starts the right one.',9.4,REG,BODY)
    p.h(444,'What would remove the contradiction?')
    p.para(466,'The cold-to-warm gain ratio would need to reach 1.01755, 1.06368 or 1.04948, respectively. Keeping one gain requires allowances of at least 2.206, 2.719 or 2.565 listed errors. Three errors remove this particular obstruction in all three cases. They do not prove the model fits.',bottom=532)
    p.h(566,'Why this is a separate calculation')
    p.para(589,'The cold comparison tiles each chain in four ways. An integer trace calculation gives rigorous eight-spin free-energy bounds. The warm comparison retains signed second-order terms and bounds every other term. No inference about entanglement comes from an incompatible set of assumptions. The previous page uses only the weaker warm reference.',bottom=673)
    p.sources(('Endpoint derivation',doc('series')),('Integer verification',BASE+'tools/heat_bounds.py'),('Warm response',doc('pair-heat')),('Source ledger',doc('evidence')))


def spread_change(p):
    p.start('Copper nitrate   /   Tensor test','Experimental design   /   No thermal model',
            'A decrease is different from a loss')
    p.para(148,'Return to the seven temperature bands. Now replace the warm model with a cold absolute floor of 0.50 for the negative spin dot. This requires a 0.40 total error cap on the published fit. Retain a common gain and the same sampling weights.',bottom=197)
    p.h(225,'A change of strength')
    p.para(248,'If every warm marginal is invariant under common spin rotations, mean concurrence must decrease by at least 0.08246. The bonds can differ. Two populations can reproduce the data without any entangled bond becoming separable.',bottom=298)
    p.rect(L,312,FULL,199,INK)
    p.tx(63,335,'What a bound on variation could force',11.4,BOLD,SNOW)
    rows=R['pair_change']['groups'][0]['cases'][17:]
    x=lambda r:101+421*r/.16
    y=lambda t:462-190*t
    for t in (0,.25,.50):
        p.ln(101,y(t),530,y(t),'#525252')
        p.tx(91,y(t)+3,f'{100*t:g}%',9,REG,SNOW,'right')
    for r in rows:
        a=float(Q(r['relative_rms']))
        b=float(r['infimum'][0])
        p.ln(x(a),y(0),x(a),y(b),'#7a7a7a',1.2)
        p.dot(x(a),y(b),4.1 if a==.02 else 3.1,SNOW if a==.02 else '#c1c1c1')
    for a in (0,.04,.08,.12,.16):
        p.tx(x(a),481,f'{100*a:g}%',9,REG,SNOW,'center')
    p.tx(x(.02)+15,397,'2% spread forces at least 24.20% loss',10.1,BOLD,SNOW)
    p.tx(101,499,'Horizontal    /    relative spread                         Vertical    /    minimum weight losing entanglement',8.6,REG,'#d8d8d8')
    p.h(543,'What a new measurement needs to resolve')
    p.para(566,'With zero one-site spin means, bound the root mean square deviation of the warm correlation tensors from their common isotropic reference, relative to its norm. A 2% cap would suffice for the marked point. The sharp limiting cap for a positive common floor is about 7.459%.',bottom=622)
    p.para(643,'The table contains no such bound. Even a bulk tensor average can miss hidden differences. A proposed two-class measurement gives 32.47% loss if an additional allowance for variation within each class is justified.',bottom=700)
    p.sources(('Sharp result',doc('pair-change')),('Trial tolerances',BASE+'examples/tensor.json'),('Cold fit',S['copper_nitrate'][0]),('Explore variation','https://nazeeh111.github.io/quantum-ruler/#change'))


def entropy_cost(p):
    p.start('Magnetic entropy   /   Any spin-half state','Theory   /   An upper bound from one bulk number',
            'Follow a link through the crystal')
    p.para(148,'Choose a displacement, then repeat it. The links trace paths even when the two spins are far apart. Each entangled pair along those paths limits the entropy of the entire sample. Neighboring links can share spins.',bottom=197)
    p.rect(L,212,FULL,129,LIGHT)
    for k in (0,1):
        y=249+k*52
        p.tx(63,y-10,['Long paths','Disjoint pairs'][k],10.5,BOLD,INK)
        p.tx(63,y+8,['One link per spin in the limit','One link per two spins'][k],9.1,REG,GRAY)
        for i in range(14):
            x=233+23.7*i
            if i<13 and (not k or not i%2):
                p.ln(x,y,x+23.7,y,BLUE,2)
            p.dot(x,y,4,BLUE)
    p.h(374,'What a high entropy rules out')
    p.table(394,['Family of pairs','Share of maximum','J/mol K, at least'],[
        ['Paths covering the bulk','79.25%','4.56719'],
        ['A complete matching','89.63%','5.16517'],
        ['Half of a matching','94.82%','5.46416']],[236,142,142],24,emphasis=0)
    p.para(517,'At the first threshold the average state at each fixed nonzero displacement is separable in a lattice with one spin per primitive cell. If all translated pairs are equivalent, this settles each individually. In a symmetric ladder the rungs are an exception until the second threshold.',bottom=581)
    p.para(605,'The key local quantity is the entropy of the pair minus the average of its two single-spin entropies. On every entangled pair it is strictly less than half the natural log of three. A second inequality bounds the sum of pair concurrences, even on overlapping links.',bottom=666)
    p.tx(L,693,'These are tests on reduced states. They do not bound the largest entangled group in the crystal.',9.8,BOLD,SEA,maxw=FULL)
    p.sources(('Path proof',doc('entropy')),('Concurrence bound',doc('amount')),('Thermodynamic inputs',BASE+'examples/entropy-work.json'),('Test entropy','https://nazeeh111.github.io/quantum-ruler/#entropy'))


def level_budget(p):
    p.start('Ytterbium selenides   /   Calorimetry','Reported plateau   /   Conditional on a level budget',
            'How much can extra levels hide?')
    d=R['levels']
    p.para(148,'Xing and colleagues report a zero-field entropy plateau near 5.8 J/mol K above 10 K in both KYbSe2 and RbYbSe2. The nominal value exceeds the spin-half maximum of 5.76315. Allow for errors and for population outside the lowest doublet.',bottom=199)
    p.h(226,'A worked hypothesis at 15 K')
    p.para(248,'Allow a total downward correction of 0.50 J/mol K and up to 1% average population outside the selected doublet. Each magnetic ion has four doublets. Neither allowance is a reported error bar.',bottom=291)
    rows=[]
    for i in [0,2,4,5,6,8]:
        r=d['rows'][i]['checks'][3]
        rows.append([pct(Q(r['higher_level_probability_upper'])),up(Q(r['required_entropy_J_per_mol_K_upper']),5),
                     down(Q(r['debit_boundary_lower_J_per_mol_K']),5),('Separable' if r['status'].endswith('separable') else 'Open')])
    p.table(308,['Excited cap','Required floor','Allowed debit','Pair mean at 5.30'],rows,[106,137,132,145],22,emphasis=3)
    p.tx(L,483,'Entropy and debit in J/mol K. Each row uses a population cap supplied independently.',9.7,REG,GRAY)
    p.para(511,'At each fixed displacement, average over positions and then select both ions in their lowest doublets. Under the highlighted assumptions this pair is separable. To say the same of every individual pair requires equivalent states and projectors under translation.',bottom=575)
    p.h(600,'What the measured line does not tell us')
    p.para(624,'For KYbSe2 the reported 17.1 meV excitation suggests a gap. A separate calculation shows how interaction bounds could certify the 1% cap. The excitation alone is insufficient. The rubidium compound needs its own level measurements.',bottom=690)
    p.sources(('Heat study',d['inputs']['sources'][1]),('Crystal-field fit',d['inputs']['sources'][2]),('Selection proof',doc('levels')),('Try a cap','https://nazeeh111.github.io/quantum-ruler/#levels'))


def vanadate_chain(p):
    p.start('Copper orthovanadate   /   BaNa2Cu(VO4)2','Endpoint hypotheses   /   A test for three spins',
            'The chains turn between layers')
    p.para(147,'Choose three consecutive spins on a strong copper chain, align them in order and average across the sample. With the conditions below, this mean state changes from genuinely three-way entangled to a mixture of states split across one of the three cuts.',bottom=199)
    p.rect(L,212,FULL,155,INK)
    from math import cos,sin,radians
    for i,(cx,angle) in enumerate([(172,-31),(440,31)]):
        v=radians(angle)
        def center(j,k):
            return cx+24*j*cos(v)-14*k*sin(v),279+24*j*sin(v)+14*k*cos(v)
        for k in range(-2,3):
            p.ln(*center(-3,k),*center(3,k),'#616161',1.1)
            for j in range(-3,4):
                p.dot(*center(j,k),2.8,'#9a9a9a')
        p.ln(*center(-1,0),*center(1,0),'#c6c6c6',2.2)
        for j in (-1,0,1):
            p.dot(*center(j,0),4.5,'#d0d0d0')
        p.tx(cx,353,['One layer','Next layer'][i],9.6,BOLD,SNOW,'center')
    p.tx(306,267,'62 degrees',10.2,BOLD,SNOW,'center')
    for a in (-12,12):
        p.ln(288,291+a,324,291-a,'#d0d0d0',.9)
    p.h(399,'What changes on the physical bonds?')
    a=R['vanadate']['cases'][103]
    assert a['aligned_triple_change'] and Q(a['cold']['trial_debit_K'])==Q('.08')
    p.table(420,['Along the chain','0.4 K lower limit','20 K upper limit'],[
        ['Entangled fraction','37.12%','16.12%'],
        ['Mean concurrence','0.31929','0.02631']],[214,153,153],24)
    p.para(513,'At least 21.00% of the same links must lose pair entanglement. The cold witness also forces 5.38% genuine weight on the three-spin mean. We cannot identify which individual triple changes.',bottom=559)
    p.h(589,'What needs to hold')
    p.para(612,'At least 95% chain spins. Cold equilibrium, exchange of at least 5.5 K and a total trial cost at most 0.08 K per chain spin. Warm time reversal for the triple and a separately valid total entropy floor of 5.58 J/mol K. The printed entropy integral raises a concern on the next page.',bottom=686)
    p.sources(('Material',S['vanadate'][0]),('Exchanges',S['vanadate'][2]),('Endpoint proof',doc('vanadate')),('Explore chains','https://nazeeh111.github.io/quantum-ruler/#vanadate'))


def heat_window(p):
    p.start('Copper orthovanadate   /   Data audit','Consistency   /   A separate calculation',
            'Which temperatures count?')
    p.para(148,'Sebastian and colleagues give 5.83 J/mol K at 20 K. The printed entropy integral starts at 2 K. Their heat-capacity measurements start at 0.4 K. Could an increment beginning at 2 K account for the number?',bottom=196)
    a=R['vanadate']['audits'][2]
    p.rect(L,209,FULL,173,LIGHT)
    p.tx(63,231,'Upper envelope for a fixed heat budget',10.2,BOLD,INK)
    x=lambda v:92+(v-2)*450/18
    u=x(float(a['latest_filled_temperature_K']))
    p.rect(92,263,u-92,72,'#dddddd')
    p.ln(92,263,542,263,COPPER,.9)
    p.ln(92,263,u,263,BLUE,2.5)
    p.ln(u,263,u,335,BLUE,1.6)
    p.ln(92,335,542,335,GRAY)
    p.tx(84,266,'0.35',9,REG,GRAY,'right')
    p.tx(84,337,'0',9,REG,GRAY,'right')
    p.tx(102,251,'Magnetic heat capacity / R',8.8,REG,GRAY)
    p.tx((92+u)/2,303,'Spend heat as early as possible',10.3,BOLD,INK,'center')
    for t in (2,5,10,12.84,15,20):
        p.tx(x(t),350,str(t),8.7,REG,GRAY,'center')
    p.tx(542,371,'Temperature, K',9,REG,GRAY,'right')
    p.h(411,'Test a deliberately generous set of limits')
    p.para(434,'Take a spin-half chain with exchange no larger than 7 K and extra available energy up to 0.60 K per spin. Allow a peak of 0.35 R throughout, above the reported 0.323 R. Even concentrating all the heat as far left as possible yields at most 5.41150 J/mol K.',bottom=497)
    p.eq(517,'The tested increment falls short by at least 0.16850 J/mol K.','This still allows a 0.25 downward correction to the reported 5.83 J/mol K.')
    p.para(604,'Moving the lower limit to 0.4 K removes this particular conflict. So does widening the peak allowance to 0.40 R. Neither identifies what was integrated. Release of the original bins and baseline could decide whether the separate total entropy comparison on the previous page applies.',bottom=684)
    p.sources(('Printed integral',S['vanadate'][1]),('Accepted version',S['vanadate'][4]),('Heat audit',BASE+'reports/heat-audit.json'),('Check a window','https://nazeeh111.github.io/quantum-ruler/#heat'))


def cut_size(p):
    p.start('Both sides   /   Simulation','Matched channels   /   Three spin directions','Can every triple miss a large group?')
    p.para(149,'For each group in a preparation, count how many of its spins are on the left and on the right. Could the smaller count always be two or less? Allow the partition to change from one preparation to another.',bottom=198)
    p.rect(L,211,FULL,136,LIGHT)
    for j,side in enumerate(('Left','Right')):
        y=250+j*57
        p.tx(65,y+4,side,10.5,BOLD)
        for i in range(14):
            x=125+30*i
            p.dot(x,y,5.7,INK if 4<=i<=6 else GRAY)
            if i<13:
                p.ln(x+6,y,x+24,y,GRAY)
    for i in (4,5,6):
        p.ln(125+30*i,256,125+30*i,301,INK,1.5)
    p.tx(306,367,'One possible placement of three spins on each side',9.4,REG,GRAY,'center')
    p.h(400,'The static test')
    p.para(423,'In the constructed thermal state, one fully separable preparation reproduces every measurement on every triple. The 28 spins can conceal the constraint in all of those data at once. A four-spin statistic distinguishes the two preparations.',bottom=474)
    p.h(507,'The dynamical test')
    p.para(530,'At 0.30 K, take a difference signal of at least 880 above 0.48 meV, a sum signal of at most 172, up to 5% additional sum intensity, and a full-period ceiling of 500. Average the same three axes. The normalized contrast exceeds 2.797.',bottom=582)
    p.eq(597,'The limit is 8/3 if every group has a small side of at most two.',
         'Some weight must join at least three spins per side in the same group.')
    p.para(679,'These are simulated limits. For a material check the absolute scale, matched momentum windows, elastic line, excitation energies and channel leakage first.',size=10.3,lead=14.2,bottom=709)
    p.sources(('Cut proof',BASE+'docs/cut.pdf'),('Measurement contract',doc('cut')),('Example',BASE+'examples/cut.json'),('Try the test','https://nazeeh111.github.io/quantum-ruler/#both-sides'))


def scan_test(p):
    p.start('Copper nitrate   /   68 energy points','Processed neutron scan   /   Conditional test','Which calibration would settle it?')
    p.para(149,'The archived table contains positive and negative central readings. Keep all 68 points. Permit one arbitrary row and simultaneous deviations of three listed errors on the rest. The assumed response already rules out two triples of readings.',bottom=197)
    p.h(230,'Where the two contradictions meet')
    p.para(253,'The only common reading is row 3, near 0.194 meV. Under the stated assumptions the arbitrary row would have to be this one. Recheck the background and the energy response there. The arithmetic cannot diagnose a detector fault.',bottom=304)
    p.table(323,['Input or decision','Condition'],[
       ['Equilibrium spin temperature','At most 0.35 K'],
       ['Gaussian standard deviation','0.030 to 0.050 meV'],
       ['Centre bias','At most 0.010 meV'],
       ['Independent pairs can fit','Gain 0.8894'],
       ['At least four spins required','Gain 0.8898 or higher']],
       [266,254],ht=24,emphasis=4)
    p.h(506,'Why the distinction matters')
    p.para(528,'Use a common normalized momentum window and a matched average of three orthogonal spin responses. The two gain results use exact energy coordinates. A positive four-spin result would require one group with at least four spins in some component of every decomposition.',bottom=586)
    p.eq(601,'Allowing energy shifts of 0.0015 meV raises the target to 0.928.',
         'Use a simultaneous bound on each energy coordinate and on the gain.')
    p.para(680,'The scale uncertainty in the processed analysis leaves both outcomes open. The one-row allowance and error multiplier are hypotheses, without an assigned confidence level.',size=10.3,lead=14.2,bottom=709)
    p.sources(('Neutron paper',BASE+'docs/scan.pdf'),('Scan assumptions',doc('scan')),('Numerical checks',BASE+'reports/copper-scan.json'),('Vary the gain','https://nazeeh111.github.io/quantum-ruler/#line-scan'))


def dimer_sweep(p):
    p.start('Yb2Be2SiO7   /   Field along [110]','Two exchange assignments   /   Model predictions','Which bond switches off?')
    p.para(149,'The two fits agree on the zero-field levels of an isolated dimer. They differ on which of the two orthogonal bonds loses entanglement and recovers as the field rises. The dark intervals mark separable pairs.',bottom=196)
    x=lambda b:146+397*b/5
    for k in range(6):
        p.ln(x(k),218,x(k),393)
        p.tx(x(k),410,str(k),9,REG,GRAY,'center')
    for i,row in enumerate(R['yb']['sweeps'][1:5]):
        p.tx(L,241+44*i,row['temperature_K']+' K',10,BOLD)
        for j,fit in enumerate(row['fits']):
            pair=fit['changing_branch']
            band=fit[pair]
            y=229+44*i+17*j
            p.tx(98,y+3,'Fit '+fit['model']+'   '+pair,8.4,REG,GRAY)
            p.ln(146,y,543,y,GRID,1)
            a,b=x(float(band['enter_T'][0])),x(float(band['leave_T'][1]))
            p.rect(a,y-4,b-a,8,INK)
    p.tx(543,428,'Field in tesla',9,REG,GRAY,'right')
    p.h(459,'A common test with an uncertain assignment')
    p.para(482,'At 1.19 to 1.21 K the entire range from 3.25 to 4 T has exactly one separable orientation in either fit. The other remains entangled. Allow the three exchanges to vary by 0.005 meV and the in-plane g value to range from 1.635 to 1.715. This is a sensitivity calculation.',bottom=536)
    p.h(572,'A way to resolve the direction')
    p.para(595,'At zero field and 0.4 K, isolate the full equal-time y signal at equal momentum magnitude near 0.970 inverse angstroms. Subtract the x-direction reading from the z-direction reading. The printed models predict opposite signs if A runs along x. Bound the residual response of all other bonds, backgrounds, leakage and missed energy. A sign alone cannot certify entanglement.',bottom=682)
    p.sources(('Experiment',S['yb'][0]),('Field intervals',doc('revival')),('Spin pairs',BASE+'docs/revival.pdf'),('Try the contrast','https://nazeeh111.github.io/quantum-ruler/#phase-pair'))


def matching_sweep(p):
    p.start('Yb2Be2SiO7   /   Proposed measurement','Unresolved labels   /   Individual pairs','Do the same bonds recover?')
    p.para(149,'Resolve one orientation. At two magnetic fields estimate the four spin populations and one real coherence. Allow each bond to be different. The endpoint tests force entangled subsets with opposite signs of one transverse correlator.',bottom=195)
    trial=next(row for row in R['yb']['endpoints'] if row['model']=='1' and row['trial_error']=='.001' and row['input']['temperature_K']=='.25')
    first=Q(trial['start']['fraction_lower'])
    last=Q(trial['end']['fraction_lower'])
    same=Q(trial['lower'])
    for j,(label,value,start) in enumerate([('Zero field',first,Q(0)),('2.90 T',last,1-last),('Required overlap',same,1-last)]):
        y=242+54*j
        p.tx(L,y+4,label,10.3,BOLD)
        p.rect(165,y-8,331,15,LIGHT)
        p.rect(165+331*float(start),y-8,331*float(value),15,INK if j==2 else GRAY)
        p.tx(RX,y+4,pct(value,2),10.3,BOLD,INK,'right')
    p.tx(165,386,'Smallest possible overlap of the two required fractions',9.2,REG,GRAY)
    p.h(417,'Trial at 0.25 K on the switching orientation of fit 1')
    p.para(440,'Use a one-sided allowance of 0.001 per entry in each set of endpoint readings. The small upper bound on the population with both spins reversed limits how much coherence can come from a small subset of bonds. The diagram places the required subsets as far apart as possible.',bottom=497)
    p.eq(518,'Every matched pair must pass through separability.',
         'This requires a continuous, real pair state in a common product basis.')
    p.para(601,'Full rank at each sign change ensures a nonzero interval. Those intervals need not coincide. A difference of 0.05 in total variation between the two sampling distributions costs five percentage points in the lower bound. Uncontrolled complex phases or a discontinuity can invalidate the passage. These inputs are targets for future measurements.',bottom=689)
    p.sources(('Endpoint data',BASE+'examples/revival.json'),('Passage proof',BASE+'docs/revival.pdf'),('Test the overlap','https://nazeeh111.github.io/quantum-ruler/#revival'),('One measured axis','https://nazeeh111.github.io/quantum-ruler/#one-axis'))


def plateau(p):
    p.start('BPCB   /   Magnetometry','Reported plateau   /   Conditional inference','How much can one reading locate?')
    p.para(149,'An experiment at 100 mK describes zero magnetization below 6.6 T. Test an upper limit at 6.4 T. If many rungs had triplet character, turning those triplets toward the field would win more energy than the leg bonds could cost.',bottom=200)
    rows=R["plateau"]["limits"]
    p.table(218,['Rung energies','Width per rung','Response below','Fraction at 3%'],[
        [label, r["width_K"]+' K',pct(r["magnetization_strictly_below"],2),
         pct(r["entangled_rung_fraction_lower"],2) if r["status"]!='open' else 'Open']
        for label,i in [('Common exchange',2),('Common exchange',3),('No transverse floor',7),
                        ('Arbitrary labels',11),('Arbitrary labels',12)] for r in [rows[i]]],
        [173,111,122,114],ht=25,emphasis=0,fs=10)
    p.para(391,'Below the response threshold the test requires entangled rungs. The last column shows the fraction guaranteed with a chosen cap of 3% of saturation. Each width limits all omitted energy terms together.',bottom=450)
    p.h(474,'Which assumptions matter?')
    p.para(497,'Assume a bulk ladder in equilibrium at most 0.12 K, g at least 2.13 and a leg exchange matrix norm at most 3.72 K. For the first two rows the mean transverse exchange is at least 3.38 K. The last two rows allow any energy depending on the pattern of rung singlets and triplets.',bottom=576)
    p.h(605,'What can be carried to other fields?')
    p.para(628,'Each lower field on the same isotherm inherits the fraction bound. The participating pairs can change. The plotted plateau, reported scatter and cantilever background do not establish a joint error bound. Validate the residual interaction width and the spin temperature separately.',bottom=705)
    p.sources(('Magnetometer',S['plateau'][0]),('Proof',BASE+'docs/plateau.pdf'),('Assumptions',doc('plateau')),('Test a cap','https://nazeeh111.github.io/quantum-ruler/#plateau'))


def spectral_shapes(p):
    p.start('DIMPY   /   Design','Two neutron spectra   /   Separate intensity scales','How much low signal could be hidden?')
    p.para(149,'Use the same sample and state in both measurements. Compare the low part of each spectrum with its own retained high part. An unknown gain on the entire odd channel or the entire even channel cancels.',bottom=200)
    p.table(219,['Channel','True edge','Low weight at most'],[
        ['Even across the rung','1.80 meV','3% of retained even'],
        ['Odd across the rung','0.25 meV','1% of retained odd']],
        [190,135,195],ht=28)
    p.h(338,'A sufficient test at 0.10 K')
    p.para(361,'Weight the antiferromagnetic half of the reciprocal period by minus the cosine of the leg momentum. Use the trace over three spin directions. Assume a leg exchange at most 1.48 meV and bound the defect in the even first moment by 2% of that moment.',bottom=432)
    p.eq(448,'The even energy would exceed 1.7126 meV.','Independent legs could reach at most 1.6907 meV.')
    p.para(543,'Include every possible elastic and unobserved low-energy contribution. Use the true energy after accounting for resolution. Additional high-energy weight in either channel can only help. The retained even signal must be positive.',bottom=609)
    p.h(635,'Why the archive remains open')
    p.para(658,'The 1.5 K separated spectrum has a leakage artifact. The separate 100 mK peak fit gives no bound on the missing low weight. At 1.5 K the proposed ratios themselves fail the test.',size=10.3,lead=14,bottom=710)
    p.sources(('Channels','https://arxiv.org/pdf/1306.1671'),('Input',BASE+'examples/shapes.json'),('Derivation',BASE+'docs/plateau.pdf'),('Change the ratios','https://nazeeh111.github.io/quantum-ruler/#shapes'))


def reduced_intervals(p):
    p.start('Cobalt niobate   /   Model','Ideal Ising chain   /   8 tesla','Keep the same 100,000 spins')
    p.para(149,'Discard the environment of a chosen interval. Could this interval be prepared by mixing states that split into two groups? Each term can use a different split, including groups that interleave.',bottom=198)
    p.table(213,['Temperature','Whole interval','Entangled pairs'],[
        ['0.35 K','Genuinely entangled','One and two steps'],
        ['7 K','Biseparable','Nearest neighbors'],
        ['8 K','Biseparable','None']],
        [118,205,197],ht=26)
    p.h(356,'How can every fixed split be entangled at 7 K?')
    p.para(379,'Any fixed split cuts an entangled neighboring pair. Yet one may prepare the same state by isolating a different spin in different terms. No term needs a group containing all 100,000 spins.',bottom=441)
    p.h(469,'What would two measurements decide?')
    p.para(492,'On a stationary chain of spin halves, measure the transverse polarization and the one-step product along the easy axis in Pauli units. Simultaneous lower limits of 0.88207 and 0.34875 would force genuine entanglement of every reduced interval from 32 through 224 sites, without assuming equilibrium.',bottom=566)
    p.h(598,'What does the crystal establish?')
    p.para(621,'The experiment measured heat capacity. The tabulated predictions use the ideal fitted chain. The 0.35 K point is below the experimental range. Glassy response complicates equilibrium at low temperature and high field. No interval length has been measured on this crystal.',bottom=698)
    p.sources(('Calorimetry',S['ising'][0]),('Proof',BASE+'docs/interval.pdf'),('Two observables',doc('interval')),('Test an interval','https://nazeeh111.github.io/quantum-ruler/#interval'))


def reproduce(p):
    p.start('Reproduction   /   Version '+__version__,'Independent checks   /   Release contents','How to challenge a result')
    p.para(148,'Start from the reported measurement and try to keep the forbidden structure alive. A negative result leaves the question open. A positive one is only as reliable as its bounds on noise, calibration and the physical response.',bottom=194)
    blocks=[
        ('01','Inspect the evidence','The source ledger links to the measurements. The release verifies two processed copper nitrate tables and a diamond detector file against specific revisions. The latter retains 2,699,997 measured counter differences.'),
        ('02','Check the inequalities','For spectral data the solver exports rational numbers. The verifier checks a feasible completion and lower-bound multipliers, or a contradiction. It does not rerun the optimizer.'),
        ('03','Challenge the physics','Run unknown.json and interference.json. Both must remain unresolved. Recheck the actual scattering conventions before reusing any signal. Scientific priority and experimental validation require further scrutiny.')]
    y=227
    for num,head,body in blocks:
        p.ln(L,y-14,RX,y-14)
        p.tx(L,y+7,num,19,BOLD,BLUE)
        p.h(y+6,head,L+53)
        p.para(y+28,body,x=L+53,w=FULL-53,size=10.5,lead=14.5,bottom=y+76)
        y+=104
    p.rect(L,533,FULL,113,INK)
    p.tx(62,554,'FROM THE SOURCE DIRECTORY',8.5,BOLD,'#cfcfcf')
    for i,cmd in enumerate(['python -m tools.fetch_archive','python -m tools.replay',
                            'python -m unittest discover -v','python -m tools.verify all']):
        p.tx(62,576+17*i,cmd,10.2,REG,SNOW)
    p.para(671,'The full numerical check needs NumPy and a C++17 compiler supporting 128-bit integers. The standalone atlas runs locally. All detailed proofs and limitations are included with the open source.',size=10.5,lead=14.5,bottom=704)
    p.sources(('Source and installation',GH),('Release '+__version__,GH+'/releases/tag/v'+__version__),
              ('Full evidence',doc('evidence')),('Numerical verification',doc('numerics')))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path,nargs='?',default=ROOT/'docs'/'measurements.pdf')
    target=parser.parse_args().output
    p=Pages(target)
    for make in (cover,logic,thermal,experiment,controls,directions,triangular,copper,field,four,square,register,network,deletion,assisted,
                 orbital,probe,spectra_limits,hidden,dimer_weight,dimer_change,energy_audit,
                 magnetometry,trajectory,echo_curve,echo_protocol,nitrogen,withheld,signed_field,hidden_pattern,
                 ge_input,ge_order,ge_drift,ge_run,cycles,cut_temperature,visibility,selected_pair,
                 series_heat,scale_audit,spread_change,entropy_cost,level_budget,vanadate_chain,heat_window,
                 cut_size,scan_test,dimer_sweep,matching_sweep,plateau,spectral_shapes,reduced_intervals,reproduce):
        make(p)
    p.finish()
    print('Typeset',p.i,'pages',target.stat().st_size,'bytes')


if __name__=='__main__':
    main()
