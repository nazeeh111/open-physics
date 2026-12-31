#!/usr/bin/env python3
"""Recompute the plotted paths and compare them with the shipped TeX."""
from decimal import Decimal as D, localcontext
from pathlib import Path

from transfer import SHOW, cost

folder=Path(__file__).resolve().parent.parent
if folder.name=='anc':
    folder=folder.parent


def point(x,y):
    return f'({x:.4f},{y:.4f})'


def paths():
    def curve(offset, roots, maximum, contacts, color):
        samples=set(D(i)/40 for i in range(181))
        samples.update(roots+contacts)
        print_x=lambda t: offset+35*t
        rows=[r'\draw['+color+'] plot coordinates {']
        for t in sorted(samples):
            height=(-t).exp()
            for root in roots:
                height*=abs(t-root)
            rows.append(point(print_x(t),D(22)+76*height/maximum))
        rows.append('};')
        for t in contacts:
            rows.append(r'\fill[pInk] '+point(print_x(t),D(98))+' circle (1.8pt);')
        for t in roots:
            rows.append(r'\draw[pInk,fill=white,line width=.75pt] '+
                        point(print_x(t),D(22))+' circle (1.9pt);')
        return rows
    with localcontext() as ctx:
        ctx.prec=45
        alpha=D('0.81002735209794775086')
        lam=D('1.199678640257733833916')
        spread=(lam**2-1).sqrt()
        rows=curve(27,[alpha-spread,alpha+spread],alpha**2+1-lam**2,
                   [0,alpha+1-lam,alpha+1+lam],'pCurve')
        rows+=curve(246,[D('0.2')],(-D('1.2')).exp(),[D('1.2')],'pDash')
        return '\n'.join(rows)+'\n'


def bars():
    rows=[]
    for i,d in enumerate(range(-9,10,2)):
        k=min(cost(d,d-1,x,y) for x in (-1,1) for y in (-1,1))
        start=39+37*i
        color='pRust' if d==7 else 'pTeal'
        y=25+D(k)*420/SHOW
        rows.append(r'\fill['+color+'] '+point(start,25)+' rectangle '+point(start+20,y)+';')
        rows.append(r'\node[anchor=north] at '+point(start+10,22)+' {$'+str(d)+'$};')
        rows.append(r'\node[anchor=south,font=\scriptsize] at '+point(start+10,y+1)+
                    ' {$'+f'{D(k)/SHOW:.3f}'+'$};')
    return '\n'.join(rows)+'\n'


if __name__=='__main__':
    for name,produce in (('profiles-paths.tex',paths),('transfer-bars.tex',bars)):
        if (folder/name).read_text(encoding='utf-8')!=produce():
            raise ArithmeticError('Plot differs from '+name)
        print('Verified',name)
