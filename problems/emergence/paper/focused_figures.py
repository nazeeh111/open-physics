"""Black and white vector figures for the focused manuscripts."""
from figures import plt,data,done,new,ticker,np,math
from pathlib import Path
import json,sys
sys.path.insert(0,'src')

def rotation():
    fig,axes=new(2.38)
    for ax,i,j in zip(axes,[40,41],[2,4]):
        r,p=data(i);c=p['cells'][j];b=c['forecasts'][0]
        t=np.r_[0.,c['grid']]
        h=np.load(r/f'cell_{j}.npz')['curve'][::3,:,2]
        observed=np.r_[p['m'],h.mean(0)]
        ax.plot(t,np.r_[p['m'],np.asarray(b['path'])[:,1]],color='.25',lw=1.,ls='--',label='Drift')
        if i==41:
            y=np.array(b['full']['quantiles'])
            ax.fill_between(t,np.r_[p['m'],y[:,0]],np.r_[p['m'],y[:,2]],color='.90',lw=0,label='Central 80%')
            ax.plot(t,np.r_[p['m'],np.asarray(b['full']['path'])[:,1]],color='k',lw=1.2,label='Diffusion')
        ax.plot(t,observed,color='.22',lw=.5,marker='o',markevery=4,ms=2.9,mfc='white',mew=.6,label='Observed mean')
        ax.axhline(0,color='.7',lw=.5,zorder=-1)
        ax.set(ylim=(-.2,.72),xlim=(0,t[-1]),yticks=[-.2,0,.2,.4,.6],xlabel=r'Time $\eta^2 j$',ylabel=r'Signed cosine $m$')
        if i==40:ax.set(title=r'(a) First test, $d=24,\ \eta=.004$')
        else:ax.set(title=r'(b) New test, $d=26,\ \eta=.00375$')
        ax.legend(loc='upper left',ncols=1 if i==40 else 2,fontsize=6.55,columnspacing=.8,handlelength=1.6)
    done(fig,'rotation')
def affine():
    fig,(ax,bx)=new(2.4)
    r,p=data(42);c=p['cells'][1];idx=1
    h=np.load(r/f'cell_{idx}.npz')['curve']
    x=np.arange(p['blocks']+1);m0=np.array(c['m0'])
    for k,ls,label in [(0,'-',r'Reference'),(1,'--','Smaller step'),(2,':','Larger step')]:
        y=np.column_stack([m0,h[:,k,:,1]])**2
        mu=y.mean(0)
        ax.plot(x,mu,color='k',ls=ls,lw=1.1,label=label)
    ax.plot(x[1:],np.mean(h[:,0,:,7]**2,axis=0),color='.55',lw=.7,label='Visible, reference')
    ax.set(xlim=(0,x[-1]),ylim=(-.02,1.02),xticks=[0,40,80,120,160],title=r'(a) Transfer at $d=64$',ylabel='Mean squared cosine',xlabel=r'Examples / $d^2$')
    ax.legend(loc='upper left',fontsize=6.5)
    import gramclock
    r,p=data(43)
    xx=np.arange(1,p['blocks']+1)
    for j,(ls,color) in enumerate([('--','.25'),('-','k'),(':','.4')]):
        c=p['cells'][j]
        _,h,_=gramclock.readall(r,p,j);m=np.array(c['initial'])[:c['long'],5]
        obs=(np.maximum.accumulate(np.column_stack([m,h[:,:,6]])**2,axis=1)[:,1:]>=.35).mean(0)
        bx.plot(xx,c['forecasts']['new'][1]['pop'],lw=.85,color=color,ls=ls,label=r'$d=%d$'%c['d'])
        bx.plot(xx,obs,lw=0,color=color,marker=['s','o','^'][j],markevery=(j*3+4,13),ms=3.2,mew=.57,mfc='white')
    bx.set(ylim=(-.02,1.04),xlim=(0,175),xticks=[0,40,80,120,160],title='(b) Independent first passages',xlabel=r'Examples / $d^2$',ylabel=r'Fraction reaching $m^2\geq .35$')
    bx.legend(loc='upper left',fontsize=6.8)
    done(fig,'affine')
def order():
    import reorder
    r,p=data(44);fig,(ax,bx)=new(2.4)
    for j,(ls,label) in enumerate([('-','Forward'),('--','Unsorted'),(':','Reverse')]):
        c=p['cells'][1];z,_,_=reorder.loadcell(r,p,1)
        t=np.arange(1,p['blocks']+1)
        ax.plot(t,np.mean(z[:,j,:,1]**2,axis=0),lw=1.,ls=ls,color=['k','.36','.62'][j],label=label)
    ax.set(xlim=(0,t[-1]),xticks=[0,100,200,300,400],xlabel=r'Examples / $d^2$',ylabel='Mean squared cosine',
        title=r'(a) Identical unordered data, $d=80$')
    ax.legend(loc='upper left',fontsize=6.8)
    bx.plot([0,440],[0,440],ls='--',lw=.75,color='.4')
    for j,c in enumerate(p['cells']):
        z,_,_=reorder.loadcell(r,p,j)
        a,time,_=reorder.alarm(c['d'],p['law'],c['sensor'],z[:,0,:,7])
        true=reorder.first(np.column_stack([c['m0'],z[:,0,:,1]])**2,.35)
        ix=np.isfinite(true)&(a<true)
        bx.plot(time[ix],true[ix],lw=0,mfc='white' if j==0 else 'k',mew=.65,ms=3.6,marker='o' if not j else '^',color='k',label=r'$d=%d$'%c['d'])
    bx.set(xlim=(0,570),ylim=(0,450),xticks=[0,120,240,360,480],yticks=[0,100,200,300,400],
        xlabel=r'Predicted check',ylabel=r'Actual check',title='(b) Strictly early alarms only')
    bx.legend(loc='upper left',fontsize=6.8)
    done(fig,'ordering')
def buffer():
    import buffer
    fig,(u,v)=new(2.34)
    r,p=data(45)
    res=buffer.score()
    for rec,mark in zip(res['cells'],['o','s','^','D']):
        d=rec['d'];x=[q['ode'] for q in rec['events']];y=[q['median'][0] for q in rec['events']]
        u.plot(x,y,color='.35',lw=.7,marker=mark,mfc='white',mew=.7,ms=3.9,label=r'$d=%d$'%d)
    u.plot([0,130],[0,130],color='k',lw=.7,ls='--')
    u.set(xlim=(0,115),ylim=(0,145),xlabel='Forecast median in buffers',ylabel='Observed median in buffers',title='(a) Four transfer levels')
    u.legend(loc='upper left',fontsize=6.65,ncols=2,columnspacing=.45,handlelength=1.35)
    j=2;c=p['cells'][j]
    h,m,_,_,_=buffer.loadcell(p,r,j)
    xx=c['B']/c['d']*np.arange(1,c['t']+1)
    for k,color,ls,t in [(0,'k','-','Cycles'),(1,'.25','--','Pairs'),(2,'.60',':','Unsorted'),(4,'.32','-.','Direct')]:
        q=(.5+2*(np.arcsin(np.clip(m[:,k],-1.,1.))/math.pi)**2).mean(0)
        v.plot(xx,q,ls=ls,color=color,lw=1.05,label=t)
    v.set(title=r'(b) Equal examples, $d=160$',xlabel=r'Examples / $d$',ylabel='Pair accuracy',ylim=(.48,1.),xlim=(0,xx[-1]))
    v.legend(loc='lower right',bbox_to_anchor=(1.,.14),ncols=2,fontsize=6.5,columnspacing=.7,handlelength=1.7)
    done(fig,'cycles')
def label():
    import word,labelorder
    from labelmoments import skill
    fig,(a,b)=new(2.45)
    w=word.score()['cells'][2:]
    for g,k,line,mark,cap in [(1,1,'-','o',r'$n=2,\ \rho=.80$'),(0,2,'--','s',r'$n=3,\ \rho=.65$')]:
        x=np.array([u['c'] for u in w])
        y=np.array([u['observed'][g][k] for u in w])
        z=np.array([u['forecast'][g][k] for u in w])
        lo,hi=np.array([[v[g][k] for v in u['ci']] for u in w]).T
        a.plot(x,z,line,lw=.9,color='k',label=cap)
        a.errorbar(x,y,yerr=[y-lo,hi-y],color='k',ms=3.1,fmt=mark,mfc='white',mew=.65,lw=.8,capsize=2.6)
    a.axhline(0,color='.65',lw=.55,zorder=-1)
    a.set(xticks=[.2,.4],ylim=(-.012,.022),yticks=[-.01,0.,.01,.02],xlim=(.177,.426),xlabel=r'Step coefficient $c$',ylabel='Projection difference',title=r'(a) Reversed responses, $d=384$')
    a.legend(loc='upper right',ncols=1,fontsize=6.4)
    r,p=data(46);c=p['cells'][3]
    s=labelorder.loadcell(p,r,3)[0]
    risk=skill(c['teacher'],s[...,1],s[...,2],s[...,3])
    grid=np.arange(1,p['checks']+1)
    b.axvline(150,lw=.65,ls=':',color='.60')
    for j,line,mark,clr,name in [(1,'-','o','k','Large first'),(0,'--','s','.25','Small first'),(2,':','^','.45','Arrival')]:
        b.plot(grid,c['forecasts'][j]['risk'],color=clr,ls=line,lw=1.05,label=name)
        b.plot(grid,risk[:,j,:].mean(0),color=clr,lw=0,marker=mark,markevery=(2+j*3,12),ms=2.85,mfc='white',mew=.6)
    b.set(xlim=(0,210),ylim=(-.09,2.18),xticks=[0,50,100,150,200],yticks=[0,.5,1,1.5,2],title=r'(b) Nonlinear prediction, $d=128$',xlabel='Check index',ylabel='Squared error')
    b.legend(loc='upper right',fontsize=6.4)
    done(fig,'label-orders')
    import even
    r,p=data(48)
    fig,axes=new(2.35)
    for ax,i,letter in zip(axes,[1,4],['a','b']):
        c=p['cells'][i];d=c['d'];v=even.loadcell(p,r,i)
        x=np.arange(1,c['T']//d+1)
        h=v['hit'][:,0,2]
        o=((h[:,None]<=x*d)&(h[:,None]>=0)).mean(0)
        ax.plot(x,c['forecast'][2]['path'],lw=1.1,color='k',label='Full seed')
        ax.plot(x,c['ablation']['path'],lw=1.,color='.38',ls='--',label='New noise alone')
        ax.plot(x,o,color='.2',lw=.43,marker='o',markevery=(len(x)%7-1 if len(x)%7 else 6,7),ms=2.7,mfc='white',mew=.6,label='Observed')
        ax.set(xlim=(round(c['T']/d*.61),x[-1]+3),ylim=(-.04,1.03),xlabel=r'Updates / $d$',ylabel='Cumulative probability',
           title='('+letter+') '+('Full vectors' if c['raw'] else 'Scalar paths')+r', $d=%d$'%d)
        ax.legend(loc='upper left',fontsize=6.7)
    done(fig,'label-reflection')

def relayfigure():
    import relay,relay_report
    r,p=data(49);score=relay_report.score()
    fig,(a,b)=new(2.4)
    x=np.arange(len(p['cells']))
    for arm,which,mark,clr,ls,label in [(0,0,'o','k','-','Fixed tilt'),(4,1,'s','.3','--','Shrinking tilt')]:
        y=[];pred=[];lo=[];hi=[]
        for c,v in zip(p['cells'],score['cells']):
            y.append(v['metrics']['estimate'][arm])
            lo.append(v['metrics']['ci'][0][arm]);hi.append(v['metrics']['ci'][1][arm])
            pred.append(c['forecast'][which][1]['prob'])
        y=np.array(y)
        a.plot(x,pred,color=clr,ls=ls,lw=1,label=label)
        a.errorbar(x,y,[y-lo,hi-y],color=clr,fmt=mark,ms=3.3,mew=.64,mfc='white',capsize=2.3,lw=.7)
    a.axvline(1.5,color='.63',ls=':',lw=.6)
    a.set(xticks=x,xticklabels=[str(v['d']) for v in p['cells']],ylabel='Fraction reaching 0.25',ylim=(-.02,1.07),xlim=(-.22,4.22),
          title='(a) Predicted and observed incidence',xlabel=r'Dimension $d$')
    a.tick_params(axis='x',labelsize=6.65)
    a.legend(loc='upper center',ncols=2,fontsize=6.45,columnspacing=.7,handlelength=1.65)
    v=relay.loadcell(p,r,1);c=p['cells'][1]
    x=np.arange(1,c['T']//c['d']+1)
    for arm,style,clr,label in [(0,'-','k','Ordered'),(1,'--','.25','Interrupted'),(2,':','.43','Arrival')]:
        m=v['curves'][:,arm]
        v2=m@relay.axis(c)[:,arm]
        b.plot(x,np.mean(.5+2*(np.arcsin(v2)/np.pi)**2,axis=0),ls=style,color=clr,label=label,lw=1.12)
    b.set(xlim=(0,x[-1]),ylim=(.495,.62),xticks=[0,20,40,60,80],yticks=[.50,.54,.58,.62],
           xlabel=r'Updates / $d$',ylabel='Mean ranking accuracy',title=r'(b) Shared full inputs, $d=256$')
    b.legend(loc='upper left',fontsize=6.6)
    done(fig,'relay')
def spinfigure():
    import spin
    r,p=data(50)
    c=p['cells'][-1];v=spin.loadcell(p,r,len(p['cells'])-1)
    x=spin.grid(c)/c['n']
    fig,(a,b)=new(2.38)
    for k,ls,m,clr,cap in [(0,'-','o','k','Split'),(1,'--','s','.22','Single'),(3,':','^','.42','Short pulse')]:
        h=v['hit'][:,k,1]
        y=((h[:,None]>=0)&(h[:,None]<=spin.grid(c))).mean(0)
        a.plot(x,c['forecast'][k]['linear'][1],color=clr,lw=1.,ls=ls,label=cap)
        a.plot(x,y,color=clr,lw=0,marker=m,markevery=(k%3,3),ms=3.,mfc='white',mew=.6)
    a.set(ylim=(-.035,1.01),xlim=(2.5,x[-1]+.1),xlabel='Sweeps',ylabel='Cumulative fraction',title=r'(a) First passage, $n=65\,536$')
    a.legend(loc='upper left',fontsize=6.6)
    arm=c['arms'][0]
    ends=np.cumsum([z[1] for z in arm['blocks']])/c['n']
    for j,line in enumerate(ends):
        if j<4:b.axvline(line,color='.73',ls=':',lw=.55)
        b.text((line+(ends[j-1] if j else 0))/2,.511,['$x$','$v$','$y$','$v$','$z$'][j],ha='center',va='center',fontsize=8)
    for k,ls,clr,label in [(0,'-','k','$x$'),(1,'--','.25','$y$'),(2,'-.','.45','$z$')]:
        b.plot(x,np.abs(v['curves'][:,0,:,k]).mean(0),ls=ls,color=clr,label=label,lw=1.1)
    b.set(ylim=(-.018,.55),xlim=(0,x[-1]),xticks=[0,2,4,6,8],yticks=[0,.1,.2,.3,.4,.5],xlabel='Sweeps',ylabel='Mean absolute component',
       title='(b) Magnetization during split order')
    b.legend(loc='upper left',bbox_to_anchor=(0,.86),ncols=3,fontsize=6.6,columnspacing=.7,handlelength=1.7)
    done(fig,'spin')

def choicefigure():
    import choice,choice_law as model
    r,p=data(51)
    values=choice.score()
    fig,(a,b)=new(2.44)
    cells=values['cells'][3:6];x=np.arange(3)
    for idx,t,style,marker,shade in [(0,'One source','-','o','k'),(1,'Split','--','s','.3')]:
        y=np.array([q['measurements']['mean'][idx] for q in cells])
        lo,hi=np.array([[v[idx] for v in q['measurements']['bounds']] for q in cells]).T
        a.plot(x,[q['I'][idx]['asymptotic'] for q in cells],ls=style,color=shade,lw=1.05,label=t)
        a.errorbar(x,y,yerr=[y-lo,hi-y],color=shade,lw=.72,fmt=marker,ms=3.6,mfc='white',mew=.72,capsize=2.3)
    a.set(xticks=x,xticklabels=['2','3','5'],xlim=(-.23,2.23),ylim=(.475,.785),yticks=[.5,.55,.6,.65,.7,.75],
        xlabel=r'First Hermite degree $k$',ylabel='Fraction correct',title=r'(a) Source choice, $d=262\,144$')
    a.axhline(.5,color='.6',lw=.55,ls=':',zorder=-1)
    a.legend(loc='upper center',ncols=2,columnspacing=1.,handlelength=1.7,fontsize=6.8)
    c=p['cells'][2];u=choice.loadcell(p,r,2);y=u['curve'][np.arange(c['n']),u['J']]
    for idx,t,ls,mark,color in [(0,'Linear','-','o','k'),(1,'Tanh','--','s','.3')]:
        L=p['horizons'][idx];m=np.array(c['clock']['cosine'][idx]);x=np.array(c['clock']['times'])
        q=.5+.5*p['lam']*model.curve(m,c['k'])
        b.plot(x[x<=L],q[x<=L],ls=ls,color=color,lw=1.05,label=t)
        vals=.5+.5*p['lam']*model.curve(y[:,idx],c['k'])
        g=np.ceil(L*c['d']*np.arange(p['checks']+1)/p['checks'])/c['d']
        b.plot(g,vals.mean(axis=0),marker=mark,color=color,ms=3.,mew=.62,mfc='white',lw=0,markevery=7)
    b.axhline(.70,color='.6',ls=':',lw=.65,zorder=-1)
    b.set(xlim=(0.,11.),ylim=(.47,.965),xticks=[0,2,4,6,8,10],yticks=[.5,.6,.7,.8,.9],
           title=r'(b) Target accuracy, $d=256$',xlabel=r'Source updates / $d$',ylabel='Correct-source accuracy')
    b.legend(loc='upper right',ncols=2,fontsize=6.8,columnspacing=1.,handlelength=1.7)
    done(fig,'choice')

if __name__=='__main__':
    funcs={'variance':rotation,'affine':affine,'order':order,'buffer':buffer,'label':label,'relay':relayfigure,'spin':spinfigure,'choice':choicefigure}
    for k in sys.argv[1:] or funcs:
        funcs[k]();print('rendered',k,flush=True)
