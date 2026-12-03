"""Analyze the predeclared paired-sweep pilot, with block and between-chain checks."""
import csv
import gzip
import math
import sys
from pathlib import Path
from statistics import mean, stdev


def read_rows(path):
    with gzip.open(path, 'rt') as f:
        records = list(csv.DictReader(f))
    if len(records) != 4096:
        raise ValueError(f'{path}: expected 4096 post-burn sweeps')
    twin = [(float(r['mode']), float(r['mode2']),
             float(r['mode_twin']), float(r['mode2_twin']))
            for r in records if r['mode_twin']]
    if len(twin) != 2048:
        raise ValueError(f'{path}: expected 2048 paired sweeps')
    return twin, mean(float(r['plaquette_trace']) for r in records)


def statistics(rows):
    # Symmetrize the two exchangeable outputs for both numerator and denominator.
    return [mean(values) for values in zip(*[
        (x*z, (x*w+y*z)/2, y*w, (x*x+z*z)/2, (x*y+z*w)/2, (y*y+w*w)/2)
        for x, y, z, w in rows])]


def quadratic(coef, v):
    a, b = v
    return coef[0]*a*a + 2*coef[1]*a*b + coef[2]*b*b


def quotient(stats, v):
    return quadratic(stats[:3], v) / quadratic(stats[3:], v)


def pooled(matrices):
    return [mean(xs) for xs in zip(*matrices)]


def evaluate(chains, v, block_size):
    # block_size is in paired observations (one every two sweeps)
    blocks = [statistics(chain[i:i+block_size]) for chain in chains
              for i in range(0, len(chain), block_size)]
    m = pooled(blocks)
    r = quotient(m, v)
    d = quadratic(m[3:], v)
    influences = [(quadratic(b[:3], v) - r*quadratic(b[3:], v))/d for b in blocks]
    return r, stdev(influences)/math.sqrt(len(influences))


def main(folder):
    output = csv.writer(sys.stdout, lineterminator='\n')
    output.writerow(['L', 'beta', 'schedule', 'criterion_ceiling', 'trace_hot', 'trace_cold',
                     'R_plaquette', 'SE64', 'SE256', 'SE512', 'chain_min', 'chain_max',
                     'R_square2', 'trained_angle_deg', 'R_holdout', 'holdout_SE256',
                     'haar_variance_ratio'])
    for side,beta in ((4,0.0),(4,2.4),(6,2.4)):
        for scheme in ('eight','eto'):
            samples = [read_rows(folder/f'L{side}-b{beta}-{scheme}-{j}.csv.gz') for j in range(4)]
            chains = [x for x,_ in samples]
            means = [m for _,m in samples]
            individual = [statistics(chain) for chain in chains]
            train = pooled(individual[:2])
            def angle_vector(deg):
                return math.cos(math.radians(deg)), math.sin(math.radians(deg))
            angle = max((i/4 for i in range(720)), key=lambda a: quotient(train, angle_vector(a)))
            holdout, holdout_se = evaluate(chains[2:], angle_vector(angle), 128)
            est = [evaluate(chains, (1,0), size) for size in (32,128,256)]
            ceiling = math.cosh((8 if scheme=='eight' else 1)*0.75*2*math.pi/side)**-2
            ratios = [quotient(x,(1,0)) for x in individual]
            out = [ceiling, mean(means[::2]), mean(means[1::2]), est[0][0],
                   *(se for _,se in est), min(ratios), max(ratios), quotient(pooled(individual),(0,1)),
                   angle, holdout, holdout_se]
            output.writerow([side,beta,scheme,*(f'{v:.8g}' for v in out),
                             f'{72*side**4*pooled(individual)[3]:.8g}' if beta==0 else ''])


if __name__ == '__main__':
    main(Path(sys.argv[1]))
