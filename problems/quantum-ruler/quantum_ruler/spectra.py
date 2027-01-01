"""Turn response intervals into spatial witnesses with exact error accounting."""
from fractions import Fraction as Q
from math import ceil, floor
import json
from hashlib import sha256
from . import linear

_MISSING = object()


def require_report(value):
    if not isinstance(value,dict) or not value:
        raise ValueError("expected a nonempty JSON object as the report")


def same_json(left,right):
    # Python equality treats true, 1 and 1.0 alike. JSON evidence is typed.
    def canonical(x):
        return json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)
    return canonical(left)==canonical(right)


SCALE = 10**10
KB_UP = Q("0.086174")  # meV/K, rounded upward


def read_json(path):
    def unique(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"duplicate JSON key {k}")
            d[k] = v
        return d
    def reject_constant(value):
        raise ValueError(f"nonfinite JSON number {value}")
    return json.loads(path.read_text(encoding='utf8'), object_pairs_hook=unique,
                      parse_constant=reject_constant)


def number(t):
    if type(t) not in (str, int):
        raise ValueError("enter decimals or fractions as strings")
    return Q(t)


def bounds(t):
    if not isinstance(t,list) or len(t) != 2:
        raise ValueError("use [lower, upper]")
    lo, hi = map(number, t)
    if hi < lo:
        raise ValueError("reversed interval")
    return lo, hi


def thermal_floor(e, temp):
    """Lower tanh^2(|E|/(2 k_B T)) using the positive series for exp."""
    if e < 0 or temp <= 0:
        raise ValueError("need nonnegative energy and positive temperature bound")
    if not e:
        return Q(0)
    x = min(Q(32), e/(KB_UP*temp))
    z = term = Q(1)
    for k in range(1, 64):
        term *= x/k
        z += term
    return Q(floor(SCALE*((z-1)/(z+1))**2), SCALE)


def _cos_point(q):
    """Enclose cos(pi q), reduced to [0,pi/2], using alternating partial sums."""
    x = q % 2
    x = min(x,2-x)
    if x > Q(1,2):
        lo, hi = _cos_point(1-x)
        return -hi, -lo
    if x == Q(1,2):
        return Q(0), Q(0)
    # A rational enclosure following from Machin's identity, checked in tests.
    pi_lo, pi_hi = Q("3.141592653589793238"), Q("3.141592653589793239")
    def series(t, n):
        val = term = Q(1)
        for k in range(1, n+1):
            term = -term*t*t/((2*k)*(2*k-1))
            val += term
        return val
    return (Q(floor(SCALE*series(pi_hi*x,11)),SCALE),
            Q(ceil(SCALE*series(pi_lo*x,12)),SCALE))


def cos_range(qlo, qhi, d):
    a, b = d*qlo, d*qhi
    if b-a >= 2:
        return Q(-1), Q(1)
    pts = [_cos_point(a), _cos_point(b)]
    pts.extend((Q((-1)**k),)*2 for k in range(ceil(a),floor(b)+1))
    return min(x for x,_ in pts), max(y for _,y in pts)


def _keys(obj, needed, optional=()):
    if not isinstance(obj,dict) or not set(needed) <= obj.keys() <= set(needed).union(optional):
        raise ValueError(f"expected {needed} with optional {optional}")


def _names(items):
    if not isinstance(items,list) or not items:
        raise ValueError("empty collection")
    ids = [row['id'] for row in items]
    if len(set(ids)) != len(ids) or not all(isinstance(k,str) and k.strip() for k in ids):
        raise ValueError("each entry needs a unique name")
    return ids


def coherence(data):
    """Bound |interference| <= 2 gamma sqrt(odd intensity * even intensity)."""
    cap = number(data.get("coherence_cap",1))
    reason = data.get("coherence_justification")
    if not 0 <= cap <= 1 or (cap < 1 and (not isinstance(reason,str) or not reason.strip())):
        raise ValueError("reducing the default coherence cap of one requires justification")
    return cap


def response_rows(lower, upper, odd, gamma):
    """Outer polytope of two coherent signals. Each tangent is conservative.

    The signed response of a derived scalar observable requires a separately
    justified additive model when both parity channels are present.
    """
    active = set(k for k,l,h in zip(odd,lower,upper,strict=True) if l or h)
    if not gamma or len(active)<2:
        yield lower,upper,""
        return
    if min(lower)<0:
        raise ValueError("a signed two-channel response requires interference already bounded")
    slopes = [Q(1,k) for k in (64,32,16,10,8,6,4,3,2)]+[
        Q(k) for k in (1,2,3,4,6,8,10,16,32,64)]
    for lam in slopes:
        z = [gamma*(lam if t else 1/lam) for t in odd]
        small = [(1-g)*(l if g<=1 else h) for g,l,h in zip(z,lower,upper)]
        large = [(1+g)*h for g,h in zip(z,upper)]
        yield small,large,":cs="+str(lam)


def compile_input(data):
    _keys(data, ('schema','source','kind','geometry','components','normalization',
                 'temperature_upper_K','distances','cells','observations','state'),
          ('periodic_columns','coherence_cap','coherence_justification'))
    if data['schema'] != 'qr-spectrum/1' or data['normalization'] != 'symmetrized-per-spin':
        raise ValueError("unsupported schema or intensity normalization")
    if data['kind'] not in ('measurement','fit','simulation','design') or not isinstance(data['source'],str) or not data['source'].strip():
        raise ValueError("give the origin and evidence class")
    if data['geometry'] not in ('chain','ladder') or data['components'] not in ('axis','trace/3'):
        raise ValueError("unsupported geometry or component convention")
    if data['state'] not in ('static-only','spin-gibbs') or (
            data['state']=='static-only' and data['components']!='trace/3'):
        raise ValueError("use spin-gibbs, or static-only with the full component average")
    ladder = data['geometry'] == 'ladder'
    channels = ('even','odd') if ladder else ('chain',)
    distances = data['distances']
    if (not isinstance(distances,list) or not distances or len(set(distances)) != len(distances)
            or any(type(d) is not int or d < (0 if ladder else 1) for d in distances)):
        raise ValueError("specify unique spatial offsets in lattice steps")
    columns = data.get('periodic_columns')
    if columns is not None:
        if not ladder or (columns!='bulk' and
                          (type(columns) is not int or columns<2 or max(distances)>columns//2)):
            raise ValueError("periodic_columns needs a valid ladder period or 'bulk'")
    gamma = coherence(data)
    shapes_allowed = columns=='bulk' or (type(columns) is int and columns>=16 and columns%2==0)
    temp = number(data['temperature_upper_K'])
    cells, observations = data['cells'], data['observations']
    ids = _names(cells)
    _names(observations)
    unseen = []
    weights, statics = {d:[] for d in distances}, {d:[] for d in distances}
    # Lower and upper bounds on the same product-ensemble covariance.
    # For each offset probe both signs of its Fourier coefficient.
    harmonics = {d:([],[]) for d in distances}
    for cell in cells:
        _keys(cell, ('id','channel','q_pi','min_abs_E_meV'), ('unseen',))
        qlo,qhi = bounds(cell['q_pi'])
        energy = number(cell['min_abs_E_meV'])
        channel = cell['channel']
        if channel not in channels or not 0 <= qlo <= qhi <= 2:
            raise ValueError("unknown channel or reciprocal-space range")
        if 'unseen' in cell:
            if cell['unseen'] is not True or (qlo,qhi,energy) != (0,2,0):
                raise ValueError("unseen mass must admit every momentum and zero energy")
            unseen.append(channel)
        f = thermal_floor(energy,temp)
        for d in distances:
            low,high = cos_range(qlo,qhi,d)
            a = ((1+low)/2 if channel=='odd' else (1-high)/2) if ladder else 1-high
            statics[d].append(a)
            weights[d].append(a*(1+f))
            if channel == 'odd':
                low,high = -high,-low
            for co, target in zip((low,-high),harmonics[d]):
                target.append(co*f if co>0 else co)
    if sorted(unseen) != sorted(channels):
        raise ValueError("include one unseen mass per channel for tails, holes and elastic weight")
    for obs in observations:
        _keys(obs, ('id','bounds','response'), ('offsets',))
        if set(obs['response']) != set(ids):
            raise ValueError("each row must address every cell, including unseen mass")
    names = sorted({name for ob in observations for name in ob.get('offsets',{})})
    if not all(isinstance(t,str) and t.strip() for t in names):
        raise ValueError("invalid offset key")
    n, k = len(ids), len(names)
    a, b, labels = [], [], []
    def add(row, rhs, label):
        a.append(row)
        b.append(rhs)
        labels.append(label)
    mass = Q(1,2) if ladder else Q(1,4)
    v = [Q(1)]*n + [Q(0)]*k
    add(v, mass, 'total:upper')
    add([-x for x in v], -mass, 'total:lower')
    for i, name in enumerate(names):
        add([Q(j==i+n) for j in range(n+k)],Q(2),'offset:'+name)
    for ob in observations:
        lo,hi = bounds(ob['bounds'])
        # measured interval contains R*x + B*z with one |z| <= 1 per key.
        # shift w=z+1 so simplex variables are nonnegative.
        coeff = [number(ob.get('offsets',{}).get(name,0)) for name in names]
        lower, upper = zip(*(bounds(ob['response'][u]) for u in ids))
        odd = tuple(c['channel']=='odd' for c in cells)
        for small,large,suffix in response_rows(lower,upper,odd,gamma):
            add(list(small)+coeff,hi+sum(coeff),ob['id']+suffix+':upper')
            add([-x for x in list(large)+coeff],-lo-sum(coeff),ob['id']+suffix+':lower')
    objectives = {}
    for d in distances:
        if data['state']=='spin-gibbs':
            objectives[f"{d}:filtered"] = weights[d]+[Q(0)]*k
            for sign,harmonic in zip(("positive","negative"),harmonics[d]):
                objectives[f"{d}:{sign}"] = harmonic+[Q(0)]*k
        if data['components'] == 'trace/3':
            objectives[f"{d}:static"] = statics[d]+[Q(0)]*k
    if ladder and shapes_allowed and data['components']=='trace/3':
        # For every fixed test ratio the measured static moment is linear.
        # Minimize its negative to upper-bound the energy per spin.
        for r in (Q(20,37),Q(21,34)):
            coeff = []
            for cell in cells:
                q0,q1 = bounds(cell['q_pi'])
                cosine = cos_range(q0,q1,1)[1]
                parity = 1 if cell['channel']=='even' else -1
                coeff.append(-Q(3,2)*cosine-parity*Q(3,4)*r)
            objectives["energy:"+str(r)] = coeff+[Q(0)]*k
    return a, b, objectives, {'variables':ids+['1+'+t for t in names], 'constraints':labels}


def _report(data, supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    a,b,objectives,order = compile_input(data)
    certs, scores, energy = {}, {}, {}
    fingerprint = sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    for key, c in objectives.items():
        proof = linear.solve(a,b,c) if supplied is _MISSING else supplied['certificates'][key]
        val = linear.verify(a,b,c,proof)
        certs[key] = proof
        if val is None:
            return dict(status='inconsistent', source=data['source'], kind=data['kind'],
                        order=order, input_sha256=fingerprint, certificates=certs)
        d,mode = key.split(':')
        if d == 'energy':
            from .geometry import direct
            n = data['periodic_columns']
            energy[mode] = {'upper':str(-val),**direct(Q(mode),-val,None if n=='bulk' else n)}
            continue
        s = scores.setdefault(d,{})
        s[mode+'_lower'] = str(val)
        if mode == 'filtered':
            s['common_factor_fraction_lower'] = str(max(Q(0),2*val-1))
        elif mode in ("positive","negative"):
            # A cosine projection samples one averaged covariance. For the
            # ladder the even-minus-odd projection gives twice that value.
            scale = 2 if data['geometry']=='ladder' else 4
            s['common_factor_fraction_lower'] = str(max(Q(s['common_factor_fraction_lower']),scale*val))
        else:
            # Mean singlet fraction is 3 S_minus - 1/2.
            s['entangled_pair_fraction_lower'] = str(max(Q(0),6*val-2))
            s['common_factor_fraction_lower'] = str(max(Q(s.get('common_factor_fraction_lower',0)),6*val-2))
    if any(Q(d['common_factor_fraction_lower']) > 1 for d in scores.values()):
        raise ValueError("unphysical lower bound, audit the intensity model")
    verdict = any(Q(d['common_factor_fraction_lower']) > 0 for d in scores.values())
    verdict = verdict or any(row['test']=='excluded' for row in energy.values())
    return dict(status='excluded' if verdict else 'unresolved', source=data['source'],
                kind=data['kind'], geometry=data['geometry'], order=order,
                offsets=scores, certificates=certs, input_sha256=fingerprint,
                state=data['state'], coherence_cap=str(coherence(data)),
                periodic_columns=data.get('periodic_columns'),shape_by_test_ratio=energy)


def analyze(data):
    return _report(data)


def verify(data, report):
    """Check the exact inequalities against source data without running search."""
    require_report(report)
    if not same_json(_report(data, report),report):
        raise ValueError("report does not follow from its certificates")
    return True
