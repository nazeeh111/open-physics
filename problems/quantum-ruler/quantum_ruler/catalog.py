"""Reproducible material records. Numeric outputs use conservative rounding."""
import json
from fractions import Fraction as Q
from math import cos, radians, sqrt
from pathlib import Path
from .archive import run_archive
from .directions import study
from .diamond import study as register_study, OBS
from .moments import study as orbital_study
from . import bridges, sweep, echo, isotope, gradient, blind, valence, routing, order, order_counts
from .twists import anisotropic
from . import ising,plateau,yb_dimer,cut,pair_map,hot_legs,field_filter,pair_heat,copper_series,pair_change,entropy_paths,levels,vanadate
from .geometry import pair_bounds, DATA, dimpy, down, up, max_covered_ratio, cost_floor, at, LEFT, RIGHT
from .matching import matching
from .plane import cftd

SOURCES = json.loads((DATA/'inputs.json').read_text())
D, B, C, P = [SOURCES[k] for k in ('dimpy','bpcb','copper_nitrate','cftd')]


def dimpy_row(temp, dm=Q(0), other=Q(0), n=None):
    if D["leg_meV"] != ["1.36","1.48"] or D["rung_meV"] != ["0.80","0.84"]:
        raise ValueError("refit the exchange box before using these certificates")
    row = dimpy(temp,other,dm,n)
    row['pair_marginals'] = pair_bounds(Q(row['energy_excess_upper']),
                                         ideal=not dm and not other,
                                         refined=len(row["bulk_knots"])==3)
    h = row['rectangle_columns']
    row['nominal_span_nm'] = down(Q(D['leg_step_angstrom'])*(h-1)/10,4) if h else None
    return row


def bpcb_row(temp, fields):
    from .field import box_bound
    if temp not in (Q(".35"), Q(".75"), Q("2.5")):
        raise ValueError("the verified runs use T = 0.35, 0.75 or 2.5 K")
    if not fields or min(fields)<6 or max(fields)>7:
        raise ValueError("use fields in the interval from 6 to 7 T")
    j,r,g = (tuple(map(Q,B[k])) for k in ('leg_K','rung_K','g_b'))
    return [dict(material="BPCB",kind="model",temperature_K=str(temp),field_T=str(h),
                 mean_concurrence_lower=down(c,7),free_margin_K=down(m,7),**detail)
            for h,c,m,detail in box_bound(fields,temp,j,r,g,warm=temp>1)]


def bpcb_high(field=Q(17), temp=Q(".35")):
    from .field import near_saturation
    high = near_saturation(Q(B["leg_K"][1]),Q(B["rung_K"][1]),Q(B["g_b"][0]),field,temp)
    return dict(material="BPCB",kind="extrapolation",temperature_K=str(temp),
                field_T=str(field),mean_concurrence_upper=up(high,9),
                four_spin_weight_upper=up(min(Q(1),2*high),9))


def distance():
    x,y,z = [float(t)*float(d) for t,d in zip(C['cell_angstrom'],C['d1_fractional'])]
    return round(sqrt(x*x+y*y+z*z+2*x*z*cos(radians(float(C['beta_deg'])))),3)


def copper_row(budget, cut=Q(1)):
    if not 0 < cut <= 1 or budget < 0:
        raise ValueError("need nonnegative error and cut fraction in (0,1]")
    y = -Q(C['intradimer_dot'])-budget
    result = dict(material="Copper nitrate",kind="fit sensitivity",temperature_K=C['T_K'],
                  absolute_error_cap=str(budget),cut_fraction=str(cut),
                  nominal_separation_angstrom=distance())
    if y > Q(3,4):
        result['status'] = "inconsistent"
        return result
    result.update(matching(y,cut))
    result["status"] = "excluded" if Q(result["entangled_fraction_lower"])>0 else "unresolved"
    return result


def pole():
    return max_covered_ratio(Q("0.10"),Q(D['pole_fit_ratio'][1]))


def absolute_threshold(maximum):
    """The lower odd moment must strictly exceed this value, meV per component."""
    if type(maximum) is not int or maximum < 0:
        raise ValueError("expected nonnegative integer")
    gap,end,short = cost_floor()
    if maximum:
        gap = 1/(1/gap+2*max(8,maximum)/(end+short))
    def threshold(leg,rung):
        s = at(rung/leg)
        return -Q(4,3)*leg*(s.bulk+gap if maximum else s.chain)
    return up(max(threshold(Q(j),Q(r)) for j in D['leg_meV'] for r in D['rung_meV']),7)


def reporting(archive=None):
    ts = list(map(Q,D['reference_temperatures_K']))
    planes = [(t,P['exchange_meV'][0]) for t in P['temperatures_K']]
    planes.append((P['earlier_T_K'],P['earlier_fit_meV'][0]))
    result = dict(
        schema="quantum-ruler/1",
        dimpy=dict(published_parity_only="unresolved",
                   ideal=[dimpy_row(t) for t in ts],
                   illustrative=[dimpy_row(t,Q('.026'),Q('.0045')) for t in ts],
                   pole=pole(), odd_first_moment_must_exceed_meV={
                       str(k):absolute_threshold(k) for k in (0,1,8,16,32,64,128)}),
        bpcb=dict(settings=[row for t,fields in B['settings']
                            for row in bpcb_row(Q(t),list(map(Q,fields)))],
                  high_field=bpcb_high(),anisotropic=[anisotropic(Q(h)) for h in
                    ['0','6','6.25','6.5','6.75','7']]),
        cftd=[cftd(Q(t),Q(j),d) for t,j in planes for d in (Q(0),Q(P['dm_stress_meV']))],
        copper=[copper_row(Q(e)) for e in ("0.15","0.2","0.3","0.4","0.5","0.6","0.65")],
        cuts=[copper_row(Q('.4'),Q(s)) for s in ('1/2','3/5','3/4','9/10','1')],
        bridges=bridges.study(),
        pair_map=pair_map.study(),
        cut=cut.study(),
        ising=ising.study(),
        plateau=plateau.study(),
        yb=yb_dimer.study(),
        hot_legs=hot_legs.study(),
        entropy=entropy_paths.study(),
        levels=levels.study(),
        vanadate=vanadate.study(),
        field_windows=field_filter.study(),
        pair_heat=pair_heat.dimer_grid(),
        magnetometry=sweep.study(D),
        echo=echo.study(),
        diamond=register_study(),
        isotope=isotope.study(),
        gradient=gradient.study(),
        blind=blind.study(),
        germanium=valence.study(),
        diagonal=routing.design(),
        pair_order=order.study(),
        order_plan=order_counts.plan(),
        sr2cuo3=orbital_study(SOURCES["sr2cuo3"]),
        kcuf3=study(SOURCES['kcuf3']),
        kybse2=study(SOURCES['kybse2'],patch=True),
        sources={k:v['sources'] for k,v in SOURCES.items() if isinstance(v,dict)})
    result['sources']['plateau']=[plateau.SOURCE[k] for k in ('reference','normalization','exchange','rotation')]
    result['sources']['ising']=[ising.SOURCE['source'],ising.SOURCE['refinement']]
    result['sources']['yb']=[yb_dimer.TABLE['source'],yb_dimer.TABLE['mu_source']]
    result['sources']['diamond']=OBS['sources']
    result['sources']['levels']=result['levels']['inputs']['sources']
    result['sources']['vanadate']=result['vanadate']['inputs']['sources']
    result['sources']['germanium']=valence.OBS['sources']
    result['diamond']['embedding']=json.loads((DATA/'embedding.json').read_text())
    for key in ('bridges','magnetometry'):
        result['sources'][key]=result[key]['inputs']['sources']
    result['sources']['echo']=result['echo']['source']['sources']
    if archive:
        from . import scan_archive
        result['line_scan']=scan_archive.study(archive)
        result['archive'] = run_archive(Path(archive),C)
        result['temperature_series']=copper_series.study(archive)
        result['pair_change']=pair_change.study(archive)
        result['sources']['temperature_series']=result['temperature_series']['sources']
    return result
