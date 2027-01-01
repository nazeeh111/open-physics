"""Train a syndrome table from independent thermal trajectories and evaluate it."""
import json,subprocess,os,sys,shutil,math
from thermal import ROOT,code,basis
from design import cube
def task(name,c,kind,bet,times,num,seed,sel=None):
    opp='Z' if kind=='X' else 'X'
    checks,logical,n=c[opp],c.get(opp.lower()),c['n']
    extra=[]
    if sel:
        extra=[int(x,16) for x in sel['extra_'+('Z' if kind=='X' else 'X')]]
        logical=int(sel['l'+('z' if kind=='X' else 'x')],16)
    assert len(basis(checks+extra+[logical]))==len(basis(checks))+len(extra)+1
    args=dict(model=name,n=n,k=c['k'],kind=kind,beta=bet,times=times,train=num,test=num,seed=seed,parity=hex(logical))
    lines=[f'{n} {len(checks)} {len(extra)} {bet} {seed} {num} {num} {len(times)}',' '.join(map(str,times))]
    for i in range(n):
        x=[j for j,a in enumerate(checks) if a>>i&1]
        y=[j+len(checks) for j,a in enumerate(extra) if a>>i&1]
        lines.append(' '.join(map(str,[(logical>>i)&1,len(x),*x,len(y),*y])))
    return args,'\n'.join(lines)+'\n'
def main():
    exe=ROOT/'work'/'trajectories'
    env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(ROOT/'work'/'clang-cache'))
    subprocess.run([os.environ.get('CXX',shutil.which('clang++') or 'c++'),'-std=c++17','-O3','-Wall','-Wextra',
                    str(ROOT/'src'/'trajectories.cpp'),'-o',str(exe)],check=True,env=env)
    design=json.loads((ROOT/'runs'/'design.json').read_text())
    benchmark=json.loads((ROOT/'runs'/'thermal.json').read_text())
    jobs=[]
    def append(name,c,beta,times,N,sel=None):
        for k in ['X','Z']:jobs.append(task(name,c,k,beta,times,N,737131+919*len(jobs),sel))
    for name in ['haah','toric']:
        append(name+'_raw',code(name,2),2,[1.,10.,40.],60000)
    append('haah_css',code('haah',2),2,[1.,10.,40.],80000,design['haah'])
    stack=next(r for r in design['rows'] if (r['f'],r['g'])==(3,5))
    append('stack_css',cube(3,5),4,[1.,10.,40.],80000,stack['incident'])
    # Larger instances use a reproducible elimination pair in the full code.
    for L in [2,3,4,5,6,8]:
        for name in ['haah','toric']:
            N=12000 if L<6 else 6000
            # beta=3 in Haah and 4 in toric at equal incident energy.
            append(f'{name}_L{L}',code(name,L),3 if name=='haah' else 4,
                   [1.,10.,40.,160.,640.],N)
    payload=str(len(jobs))+'\n'+''.join(x for _,x in jobs)
    res=subprocess.run([str(exe)],input=payload,text=True,check=True,capture_output=True)
    data=[]
    for (args,_),line in zip(jobs,res.stdout.splitlines(),strict=True):
        moves,checked,*nums=map(int,line.split())
        assert len(nums)==5*len(args['times'])
        r=dict(args,moves=moves,audit_moves=checked)
        for i,key in enumerate(('correct','table_hits','zero_guess','greedy','trained_syndromes')):
            r[key]=nums[i::5]
        scores=[v/args['test'] for v in r['correct']]
        if args['model'] in ['haah_raw','haah_css','toric_raw','stack_css']:
            if args['model']=='haah_css':
                row=next(x for x in design['haah_test'] if (x['beta'],x['mod'])==(2,0))
                expected=row['P_'+args['kind']][row['times'].index(40)]
            elif args['model']=='stack_css':
                expected=stack['incident']['P_'+args['kind']]
            else:
                row=next(x for x in benchmark['rows'] if (x['model'],x['beta'],x['disorder'])==(args['model'].split('_')[0],2,0))
                expected=row[args['kind']]['P_correct'][benchmark['times'].index(40)]
            r['optimal40']=expected
            # A trained decoder may lose to maximum likelihood, especially on a high-rank sector.
            assert scores[-1] <= expected+math.sqrt(math.log(1e6)/(2*args['test']))
        print(args['model'],args['kind'],moves,checked,[round(x,5) for x in scores],r.get('optimal40',''),flush=True)
        data.append(r)
    (ROOT/'runs'/'trajectories.json').write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':main()
