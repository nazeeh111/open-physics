"""Check a source-preserving subset of the upstream imports, using the project Lean runtime.

Run from a Lake-ready pinned checkout, with the path to a separate scratch
directory. Only imports are changed. Seven umbrella imports are specialized,
and three downstream modules import additional probability, matrix and real-analysis lemmas. Upstream files remain untouched. This route gives an independent
recompilation of the listed declarations, not a replay of RegistryChallenge.
"""
from pathlib import Path
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import time

import verify

HERE = Path(__file__).resolve().parent
ROOTS = ['DepolarizingCriterion.Capacity.Examples']
NARROW = [
    'Mathlib.Tactic.Ring', 'Mathlib.Tactic.NormNum', 'Mathlib.Tactic.FieldSimp',
    'Mathlib.Tactic.Positivity', 'Mathlib.Tactic.Linarith', 'Mathlib.Tactic.FinCases',
    'Mathlib.Tactic.LinearCombination', 'Mathlib.Tactic.NoncommRing',
    'Mathlib.Tactic.FunProp', 'Mathlib.Tactic.GCongr', 'Mathlib.Tactic.Abel',
    'Mathlib.Analysis.Matrix.PosDef', 'Mathlib.Analysis.Matrix.Spectrum',
    'Mathlib.Analysis.Matrix.Order', 'Mathlib.Analysis.Complex.PhragmenLindelof',
    'Mathlib.Analysis.SpecialFunctions.Complex.LogBounds',
    'Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform',
    'Mathlib.Analysis.SpecialFunctions.Log.NegMulLog',
    'Mathlib.Analysis.Calculus.ParametricIntegral',
    'Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus',
    'Mathlib.Probability.Distributions.Gaussian.Real', 'Mathlib.Probability.Moments.ComplexMGF',
]
IMP = re.compile(r'^(?:public )?(?:meta )?import\s+([A-Za-z0-9_.]+)', re.M)
WIDE = re.compile(r'^public import Mathlib(?:\.Tactic)?$', re.M)
def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main(argv=None):
    p = argparse.ArgumentParser()
    p.add_argument('checkout', type=Path)
    p.add_argument('scratch', type=Path)
    p.add_argument('--skip-build', action='store_true')
    p.add_argument('--minimum-free-gib', type=float, default=4)
    p.add_argument('--prepare', choices=('analysis', 'examples', 'coding'),
                   help='prepare just the selected independent imports before a full check')
    p.add_argument('--modules-only', action='store_true',
                   help='return after compiling the dependency graph for bridge.py')
    args = p.parse_args(argv)
    root = args.checkout.resolve(strict=True) / 'lean'
    work = args.scratch.resolve()
    require(not work.is_relative_to(root), 'place scratch outside the original tree')
    work.mkdir(parents=True,exist_ok=True)
    os.environ.setdefault('LEAN_NUM_THREADS','2')
    verify.audit_pin(root)
    modules = {}
    def read(name):
        if name in modules:
            return
        src = Path(*name.split('.')).with_suffix('.lean')
        original = (root/src).read_text()
        for dep in IMP.findall(original):
            if dep.startswith('DepolarizingCriterion.'):
                read(dep)
        focused = WIDE.sub('\n'.join('public import '+i for i in NARROW), original)
        extra = {
            'DepolarizingCriterion.Capacity.QubitCode': [
                'Mathlib.Analysis.InnerProductSpace.Positive'],
            'DepolarizingCriterion.Capacity.LossFunction': [
                'Mathlib.MeasureTheory.Measure.LevyConvergence'],
            'DepolarizingCriterion.Capacity.GoodCombination': [
                'Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp',
                'Mathlib.Analysis.Complex.ExponentialBounds'],
        }.get(name, [])
        if extra:
            last = list(IMP.finditer(focused))[-1].end()
            focused = focused[:last] + ''.join('\npublic import '+m for m in extra) + focused[last:]
        require(re.sub(r'^public import Mathlib.*$', '', focused, flags=re.M).strip().replace('\n','') ==
                re.sub(r'^public import Mathlib.*$', '', original, flags=re.M).strip().replace('\n',''),
                'non-import change in '+name)
        modules[name]=(src,original,focused)
    roots=ROOTS
    if args.prepare=='coding':
        roots=['DepolarizingCriterion.Capacity.CodingRate']
    if args.prepare=='analysis':
        roots=['DepolarizingCriterion.Capacity.' + m for m in
               ('EntireUniqueness','GaussianTransform','ExponentialMoments',
                'GaussianAverage','GoodCombination','ProductLimits')]
    if args.prepare=='examples':
        roots=['DepolarizingCriterion.Foundations.' + m for m in
               ('TwoUseObstruction','WPairPolynomial','IntegerCertificate',
                'RepetitionSubspace','WalshChannel')]
    for name in roots:
        read(name)
    by_file = {name for name,(_,o,m) in modules.items() if m != o}
    print('Focused dependency closure:', len(modules), 'modules. Import adjustments:',
          ', '.join(sorted(by_file)), flush=True)
    graph = set()
    for _,_,source in modules.values():
        graph.update(m for m in IMP.findall(source) if m.startswith('Mathlib.'))
    print('Direct Mathlib modules',len(graph),flush=True)
    def space():
        require(shutil.disk_usage(work).free > args.minimum_free_gib*(1<<30),
                'insufficient scratch space')
    space()
    if not args.skip_build:
        subprocess.run(['lake','--no-cache','build',*('+'+m for m in sorted(graph))],
                       cwd=root,check=True)
    paths = verify.run(root, 'lake','--no-cache','env','printenv','LEAN_PATH').strip().split(os.pathsep)
    os.environ['LEAN_PATH'] = os.pathsep.join([str(work)]+[str((root/s).resolve()) for s in paths
            if (root/s).resolve() != (root/'.lake/build/lib/lean').resolve()])
    require(verify.TOOLCHAIN in verify.run(work,'lean','--version'), 'wrong external Lean')
    opts=['lean','-j2','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
    cache={}
    failures=[]
    for index,(name,(src,o,m)) in enumerate(modules.items(),1):
        path = work/src
        path.parent.mkdir(parents=True,exist_ok=True)
        obj = path.with_suffix('.olean')
        deps = [d for d in IMP.findall(m) if d.startswith('DepolarizingCriterion.')]
        if any(d not in cache for d in deps):
            continue
        stamp = digest((verify.REV + verify.TOOLCHAIN + m + ''.join(cache[d] for d in deps)).encode())
        pin = path.with_suffix('.checked')
        if path.exists() and obj.exists() and pin.exists() and path.read_text()==m and pin.read_text()==stamp:
            cache[name]=stamp
            continue
        space()
        print(f'[{index}/{len(modules)}] {name}',flush=True)
        path.write_text(m)
        proc=subprocess.run([*opts,'-o',str(obj.relative_to(work)),str(src)],cwd=work,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        log=path.with_suffix('.verification.log')
        log.write_text(proc.stdout)
        if proc.returncode:
            print(proc.stdout[:1500],flush=True)
            failures.append(name)
            continue
        require('declaration uses '+chr(39)+'sorry' not in proc.stdout,'admitted proof')
        pin.write_text(stamp)
        cache[name]=stamp
    require(not failures, 'failed declarations: '+str(failures))
    require(len(cache)==len(modules), 'incomplete module set')
    if args.modules_only:
        require(not args.prepare, 'full dependency graph needed')
        require(len(cache)==45,'unexpected dependency count')
        return
    if args.prepare:
        print('Prepared',args.prepare,'only. Operational check still required.',flush=True)
        return
    src=(HERE/'Operational.lean').read_text()
    names=set(re.findall(r'^#print axioms (\S+)$',src,re.M))
    extra={'DepolarizingCriterion.quadratic_criterion','DepolarizingCriterion.depolarizing_capacity_pos',
           'DepolarizingCriterion.quantumCapacity_eq_zero_of_isAntidegradable'}
    src += ''.join('\n#print axioms '+t for t in sorted(extra))+'\n'
    out=verify.run(work,*opts,'-DwarningAsError=true','--stdin',source=src)
    result=verify.reports(out,names|extra)
    print(out,flush=True)
    verify.audit_pin(root)
    print('Axiom audit passed for',len(result),'declarations.',flush=True)
if __name__=='__main__':
    main()
