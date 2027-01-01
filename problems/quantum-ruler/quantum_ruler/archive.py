"""Audit the two measured-data reductions accompanying the Scheie tutorial."""
from fractions import Fraction as Q
from hashlib import sha256
from math import exp, tanh, sqrt
from pathlib import Path


def _read(folder, config, name):
    data = (Path(folder)/name).read_bytes()
    if sha256(data).hexdigest() != config['data_sha256'][name]:
        raise ValueError(f"{name} differs from the pinned bytes")
    return [[Q(x) for x in line.split()] for line in data.decode('ascii').splitlines()
            if line.strip() and not line.startswith('#')]


def run_archive(folder, config):
    temperatures, y, errors = _read(folder, config, 'CopperNitrate_SdotS.dat')
    spectrum = _read(folder, config, 'CopperNitrate_Swq_2pid.dat')
    if not (len(temperatures) == len(y) == len(errors) == 7 and len(spectrum) == 68):
        raise ValueError("unexpected tutorial schema")
    # Reproduce the original forward rectangle rule, preserving negative bins.
    e, s, ds = zip(*([float(x) for x in row] for row in spectrum))
    de = [b-a for a,b in zip(e,e[1:])]
    de.append(de[-1])
    kt = 8.617333262e-2*.3
    w = [4*(1-exp(-a/kt))*tanh(a/(2*kt))*d for a,d in zip(e,de)]
    qfi = sum(a*b for a,b in zip(w,s))
    stat = sqrt(sum((a*b)**2 for a,b in zip(w,ds)))
    # A normalized point at 3/4 is not an absolute calibration. Infer the
    # entire possible scale interval, anchored at the coldest reported fit.
    ylo = [value-2*err for value,err in zip(y,errors)]
    yhi = [value+2*err for value,err in zip(y,errors)]
    cold = -Q(config['intradimer_dot'])-2*Q(config['reported_error'])
    scale_lo = cold/yhi[0]
    scale_hi = Q(3,4)/max(ylo)
    if min(ylo) < 0 or not 0 < scale_lo <= scale_hi:
        raise ValueError("inconsistent scale box")
    rows = []
    for i,t in enumerate(temperatures):
        lo = max(cold if i == 0 else 0, scale_lo*ylo[i])
        hi = min(Q(3,4),scale_hi*yhi[i])
        if lo > hi:
            raise ValueError("incompatible physical interval")
        rows.append(dict(kelvin=round(float(t),3), lower=lo*10**6//1/10**6,
                         upper=-((-hi*10**6)//1)/10**6,
                         forced_fraction=(max(Q(0),2*lo-Q(1,2))*10**6//1)/10**6))
    # This upper limit needs no absolute low-temperature anchor. A common
    # positive gain and the singlet projector bound every point from above.
    warm = scale_hi*yhi[-1]
    drift = Q(1,4)/warm-1
    digitization = (max(ylo)-3*yhi[-1])/4
    warm_test = dict(kind="common gain, no cold anchor",
                     maximum_at_kelvin=round(float(temperatures[ylo.index(max(ylo))]),3),
                     warm_at_kelvin=round(float(temperatures[-1]),3),
                     upper_negative_dot=str(warm),
                     relative_increase_to_threshold=str(drift),
                     absolute_table_error_to_threshold=str(digitization),
                     if_equivalent_and_rotation_invariant=(
                         "separable" if warm <= Q(1,4) else "unresolved"))
    return dict(points=len(e), negative_bins=sum(v<0 for v in s),
                warm_pair=warm_test,
                qfi_tutorial=round(qfi,7), statistical_only=round(stat,7),
                with_illustrative_scale_error=round(sqrt(stat**2+(.2*qfi)**2),7),
                rows=rows)
