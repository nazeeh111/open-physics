"""Integer planning envelopes for the explicit matched-channel control."""
from fractions import Fraction as Q
from math import isqrt, ceil
from pathlib import Path
from copy import deepcopy
from quantum_ruler.spectra import read_json, thermal_floor
from quantum_ruler.counts import _tail, count_report
from quantum_ruler.geometry import down, up
from quantum_ruler.catalog import absolute_threshold


def planning_example(multiplier):
    """Bound the worst reported result on a simultaneous high-probability event."""
    data = read_json(Path(__file__).resolve().parents[1]/'examples/counts.json')
    t = _tail(4,Q('0.01'))
    # With probability >= .99 all four integer counts lie within these envelopes.
    # For any such observation, the reduction intervals are contained in the hull
    # of the four endpoint reductions. Use the whole hull to plan conservatively.
    from quantum_ruler.counts import reduce_counts
    from quantum_ruler.spectra import analyze
    def envelope(mean):
        w = isqrt(2*mean*t)+1
        return max(0,mean-w), mean+w+t
    rowsets = []
    for a,b in [(0,0),(0,1),(1,0),(1,1)]:
        q = deepcopy(data)
        for ob in q['observations']:
            ob['foreground'] = envelope(multiplier*ob['foreground'])[a]
            ob['background'] = envelope(multiplier*ob['background'])[b]
            ob['counts_per_unit'] = [multiplier*v for v in ob['counts_per_unit']]
        rowsets.append(reduce_counts(q)[0])
    for j,obs in enumerate(rowsets[0]['observations']):
        lo = min(Q(o['observations'][j]['bounds'][0]) for o in rowsets)
        hi = max(Q(o['observations'][j]['bounds'][1]) for o in rowsets)
        obs['bounds'] = [str(lo),str(hi)]
    result = analyze(rowsets[0])
    fraction = Q(result['offsets']['0']['common_factor_fraction_lower'])
    return dict(exposure_multiplier=multiplier,decision=result['status'],
                common_factor_fraction_lower=down(fraction))


def plan():
    rows = []
    for t in (".07",".1",".5","1.5","2.5","4"):
        for e in (".2",".25",".32",".5"):
            f=thermal_floor(Q(e),Q(t))
            rows.append(dict(temperature_K=t,minimum_energy_meV=e,
                             odd_over_even_must_exceed=up(Q('1.2')/f,5)))
    return dict(kind='design only',even_missing_per_seen="0.20",
                parity_requirements=rows,control_power=[planning_example(i) for i in (1,2,4,8)],
                moments_meV={str(k):absolute_threshold(k) for k in (0,1,8,16,32,64,128)})


if __name__=="__main__":
    import json
    print(json.dumps(plan(),indent=2))
