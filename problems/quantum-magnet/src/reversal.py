"""Full interacting selector. See reversal.cpp for all microscopic clocks.
Run with ./run src/reversal.py. The stored runs include unpruned audits,
exploratory trajectories, then paired field responses using common clocks.
"""
import json,subprocess,os,shutil,math
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def experiments():
    audit=[(16,16,1.2,.125,.001,4,376421,0,2),
           (16,16,1.2,.125,.001,4,376421,1,1),
           (64,64,1.,.125,.0001,5,9152,0,1),
           (64,64,1.,.125,.0001,5,9152,1,1),
           (64,16,.7,.0625,.0003,2,734891,0,1),
           (64,16,.7,.0625,.0003,2,734891,1,1)]
    pilot=[(L,64,1.,h,1.e-7,64,54183,1,0) for L,h in ((256,.125),(1024,.125),(1024,0.))]
    paired=[(L,64,.94,h,1.e-7,192,seed,1,0)
            for L,seed in ((64,825091),(256,825091),(256,825092),(256,825093),(1024,825091))
            for h in (0.,.125,.25)]
    return [('audit',t) for t in audit]+[('pilot',t) for t in pilot]+[('paired',t) for t in paired]
def main():
    exe=ROOT/'work'/'interacting'
    env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(ROOT/'work'/'clang-cache'))
    subprocess.run([os.environ.get('CXX',shutil.which('clang++') or 'c++'),'-std=c++17','-O3',
                    '-Wall','-Wextra','-pedantic',str(ROOT/'src'/'reversal.cpp'),'-o',str(exe)],
                   check=True,env=env)
    trials=experiments()
    rows=[]
    with subprocess.Popen([str(exe)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as worker:
        for role,args in trials:
            worker.stdin.write(' '.join(map(str,args))+'\n')
            worker.stdin.flush()
            s=worker.stdout.readline()
            if not s:raise RuntimeError((args,worker.poll()))
            row=json.loads(s);row['group']=role
            L,P,b,h,r,T,seed,prune,_=args
            assert tuple(row[k] for k in ('L','P','beta','h','slow_rate','seed','pruned'))==(L,P,b,h,r,seed,prune)
            assert row['samples'][-1][0]==T and row['samples'][0]==[0,L*L]
            assert all(0<=n<=L*L for t,n in row['samples'])
            assert row['target_events']<=row['fast_events']
            assert row['slow_events']<=row['slow_total']
            assert row['rare_sites']==24*L-144 and row['pin_cost']==34*L+120
            assert abs(row['target_events']-T*L*L)<7*math.sqrt(T*L*L)
            if role=='audit' and prune:
                for key in ['target_events','target_hash','samples','rare_sites','pin_cost','slow_total']:
                    assert row[key]==rows[-1][key],key
            if role=='paired' and h:
                for key in ['target_events','fast_planes','fast_events','slow_total','slow_events']:
                    assert row[key]==rows[-1][key],key
            print(role,L,b,h,seed,row['target_events'],row['samples'][-1][1]/(L*L),row['slow_changes'],flush=True)
            rows.append(row)
        worker.stdin.close()
        if worker.wait():raise RuntimeError(worker.returncode)
    data=dict(rows=rows,simulated_fast=sum(x['fast_events'] for x in rows),
              accepted_slow=sum(x['slow_changes'] for x in rows),
              simulated_slow=sum(x['slow_events'] for x in rows),
              direct_checks=sum(x['direct_checks'] for x in rows))
    (ROOT/'runs'/'reversal.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
if __name__=='__main__':main()
