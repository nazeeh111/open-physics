"""Analyze spatial witnesses or replay a named material case."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from .moments import moment
from .tags import setting
from .sweep import threshold
from . import bridges
from .diamond import assistance, analyze_register
import sys
from . import __version__
from .archive import run_archive
from .catalog import C, bpcb_row, bpcb_high, copper_row, dimpy_row, pole, reporting
from .geometry import direct
from .directions import fisher
from .twists import anisotropic
from .plaquettes import polarization, direct as plaquette_test
from .plane import cftd, plane_direct
from .spectra import read_json


def parser():
    p = argparse.ArgumentParser(prog="quantum-ruler",description=__doc__)
    p.add_argument("--version",action="version",version=__version__)
    sub = p.add_subparsers(dest="action",required=True)
    for cmd, label in (("analyze","deterministic certificate for a measurement contract"),
                       ("verify","check against the input without optimizing")):
        a = sub.add_parser(cmd,help=label)
        a.add_argument("input",type=Path)
        if cmd=="verify":
            a.add_argument("report",type=Path)
    a=sub.add_parser("ising",help="genuine entanglement of a reduced interval in an ideal CoNb2O6 fit")
    a.add_argument("--field",type=Q,choices=(Q("6.5"),Q("8")),required=True,metavar="6.5|8")
    a.add_argument("--temperature",type=Q,required=True,help="spin temperature in kelvin")
    a.add_argument("--sites",type=int,default=100000,help="interval size, at least 48 at 6.5 T or 32 at 8 T")
    a=sub.add_parser("yb-pair",help="field sweep in the two isolated-dimer fits of Yb2Be2SiO7")
    a.add_argument("--model",choices=("1","2"),default="1")
    a.add_argument("--sublattice",choices=("A","B"),default="A")
    a.add_argument("--temperature",type=Q,required=True,help="temperature in K")
    a.add_argument("--field",type=Q,required=True,help="field along [110] in tesla")
    a=sub.add_parser("cut-target",help="odd / full-period threshold for at least k spins on each side")
    a.add_argument("--each",type=int,required=True,help="target number of spins on each side")
    a.add_argument("--axes",type=int,choices=(1,2,3),required=True)
    a.add_argument("--temperature",type=Q,required=True)
    a.add_argument("--energy",type=Q,required=True,help="true odd energy floor in meV")
    a.add_argument("--even",type=Q,required=True,help="seen even upper / full-period sum upper")
    a.add_argument("--tail",type=Q,required=True,help="unseen even / seen even cap")
    a=sub.add_parser("cut-family",help="separable three-spin marginals and a forced crossing")
    a.add_argument("--m",type=int,required=True,help="use 6m+2 sites on each side")
    a=sub.add_parser("copper-scan",help="test the 68-point copper-nitrate scan with an explicit response budget")
    a.add_argument("archive",type=Path)
    a.add_argument("--gain",type=Q,default=Q(".9"),help="lower physical units per table unit")
    a.add_argument("--errors",type=Q,default=Q(3),help="simultaneous error allowance in listed units")
    a.add_argument("--min-width",type=Q,default=Q(".03"),help="minimum Gaussian standard deviation in meV")
    a.add_argument("--bad",type=int,choices=(0,1),default=1,help="maximum arbitrary rows")
    a.add_argument("--sample-error",type=Q,default=Q(0),help="independent point-coordinate drift in meV")
    a.add_argument("--one-axis",action="store_true",help="do not assume a spin trace")
    a=sub.add_parser("copper-replay",help="verify explicit thermal completions against all 68 samples")
    a.add_argument("archive",type=Path)
    a=sub.add_parser("pair-map",help="classify any two sites of the uniform zero-field DIMPY model")
    a.add_argument("--temperature",required=True,type=Q)
    a.add_argument("--offset",required=True,type=int,help="absolute column separation")
    a.add_argument("--legs",required=True,choices=("same","opposite"))
    a=sub.add_parser("hot-legs",help="sufficient temperature for a whole-leg separable mixture in the DIMPY model")
    a.add_argument("--temperature",required=True,type=Q,help="temperature floor in K")
    a.add_argument("--argument",type=Q,default=Q("1.70"),help="positive series test point above one")
    a=sub.add_parser("field-window",help="finite field-filter prediction and discrimination limit for the DIMPY model")
    a.add_argument("--temperature",required=True,type=Q)
    a.add_argument("--field",required=True,type=Q,help="magnitude along the conserved a axis, in T")
    a.add_argument("--rungs",required=True,type=int)
    a=sub.add_parser("pair-heat",help="thermal bounds for one selected copper nitrate pair")
    a.add_argument("--temperature",required=True,type=Q)
    a.add_argument("--allowance",type=Q,default=Q(0),help="temperature half-width in K")
    a.add_argument("--profile",choices=tuple(bridges.TABLE["scenarios"]),default="dispersion")
    a.add_argument("--mode",choices=("width","exchange","distinct"),default="distinct")
    a.add_argument("--extra",type=Q,default=Q(0),help="local defect spectral diameter in meV")
    for cmd,label in (("copper-audit","check endpoint calibration in a specified equilibrium model"),
                      ("copper-change","bound changes on matched bonds without specifying a Hamiltonian")):
        a=sub.add_parser(cmd,help=label)
        a.add_argument("directory",type=Path)
        a.add_argument("--errors",type=Q,default=Q(2),help="tabulated error multiplier")
        if cmd=="copper-audit":
            a.add_argument("--profile",choices=tuple(bridges.TABLE["scenarios"]),default="dispersion")
            a.add_argument("--notebook",action="store_true",help="also verify the separately fetched notebook as data")
        else:
            a.add_argument("--anchor",type=Q,required=True,help="assumed physical cold magnitude floor")
            a.add_argument("--drift",type=Q,default=Q(0),help="warm relative gain drift")
            a.add_argument("--absolute",type=Q,required=True,help="absolute warm RMS allowance")
            a.add_argument("--relative",type=Q,required=True,help="relative warm RMS allowance")
            a.add_argument("--identical",action="store_true",help="assume all warm pairs have identical marginals")
            a.add_argument("--exceptions",type=Q,default=Q(0),help="exception fraction for the separate mean decrease test")
    a=sub.add_parser("entropy",help="path and matching ceilings from a direct spin-half entropy floor")
    a.add_argument("--lower",type=Q,required=True,help="J per mole of spin halves per K")
    from .entropy_paths import LABELS
    a.add_argument("--symmetry",choices=LABELS,default="no-symmetry")
    a=sub.add_parser("doublets",help="sensitivity to higher-level populations in KYbSe2 and RbYbSe2")
    a.add_argument("--debit",type=Q,required=True,help="downward entropy allowance in J per mole of Yb per K")
    a.add_argument("--outside",type=Q,required=True,help="upper level population cap supplied as a hypothesis")
    a.add_argument("--equivalent",action="store_true",help="assume equivalent state and target projectors")
    a=sub.add_parser("vanadate",help="copper chain sensitivity with a separately justified total entropy")
    a.add_argument("--temperature",type=Q,default=Q(".4"),help="cold temperature ceiling in K")
    a.add_argument("--cost",type=Q,required=True,help="cold debit in K per backbone spin")
    a.add_argument("--debit",type=Q,required=True,help="downward correction to the candidate total entropy")
    a.add_argument("--chain-fraction",type=Q,default=Q(".95"))
    a.add_argument("--reversal",action="store_true",help="assume time reversal of the warm aligned triple")
    a = sub.add_parser("register",help="replay the prepared diamond register under a chosen uncertainty model")
    a.add_argument("--errors",type=Q,required=True,help="printed error multiplier for state overlaps")
    a.add_argument("--bias",type=Q,required=True,help="extra absolute state-overlap uncertainty")
    a.add_argument("--coordinate-errors",type=Q,default=Q(2),help="coordinate fit error multiplier")
    a.add_argument("--extra-angstrom",type=Q,default=Q(0),help="extra radius on every Cartesian coordinate")
    a.add_argument("--loss",type=Q,default=Q(0),help="maximum loss from ideal parity correction on the same input")
    a = sub.add_parser("assist",help="what an ideal parity measurement can recover from GHZ overlap")
    a.add_argument("--lower",type=Q,required=True,help="GHZ projector lower expectation")
    a.add_argument("--loss",type=Q,default=Q(0),help="maximum loss from ideal parity correction on the same input")
    from .isotope import SCENARIOS
    a=sub.add_parser("valence",help="replay the Ge square with a joint probability error budget")
    a.add_argument("--error",type=Q,required=True,help="absolute error per mean, including transfer")
    a.add_argument("--distance",type=Q,default=Q(0),help="upper trace distance in the separate mismatch test only")
    a=sub.add_parser("order-plan",help="allocate three batches to test a reversal of pair order")
    a.add_argument("--target",type=Q,nargs=3,metavar=("H","V","D"),default=list(map(Q,(".78",".66",".8"))),
                   help="target detected rates for two initial settings and one later setting")
    a.add_argument("--tangent",type=Q,default=Q(".915"),help="fixed tangent parameter in (2/3, 3/2)")
    a.add_argument("--risk",type=Q,default=Q(".01"))
    a.add_argument("--miss",type=Q,default=Q(".05"))
    a.add_argument("--false-positive",type=Q,default=Q(".01"))
    a.add_argument("--operator-error",type=Q,default=Q(".003"))
    a.add_argument("--drift",type=Q,default=Q(".005"))
    a=sub.add_parser("order",help="bound all six original pair concurrences from joint tests on four qubits")
    a.add_argument("--horizontal",type=Q,required=True,help="joint probability floor for pairs 12 and 34")
    a.add_argument("--vertical",type=Q,required=True,help="joint probability floor for pairs 23 and 14")
    a.add_argument("--after-diagonal",type=Q,help="joint floor for pairs 13 and 24 on a later preparation")
    a=sub.add_parser("cycle",help="minimum ensemble weight required by two ideal covering probability floors")
    a.add_argument("--pairs",type=int,required=True,help="number of pairs per matching on one alternating cycle")
    a.add_argument("--dimension",type=int,default=2,help="local Hilbert dimension")
    a.add_argument("--first",type=Q,required=True)
    a.add_argument("--second",type=Q,required=True)
    a=sub.add_parser("isotope",help="diamond geometry with the nitrogen included")
    a.add_argument("--profile",choices=SCENARIOS,default="wide")
    a.add_argument("--errors",type=Q,default=Q(2))
    a.add_argument("--bias",type=Q,default=Q(".01"))
    a=sub.add_parser("gradient",help="design one balanced four-nucleus phase challenge")
    a.add_argument("--overlap",type=Q,required=True,help="lower overlap with the five-qubit target state")
    a.add_argument("--phase",type=Q,default=Q(".29"),help="separation at one nuclear site, in radians")
    a.add_argument("--error",type=Q,default=Q(0),help="absolute separation uncertainty per site")
    a.add_argument("--offset",type=Q,default=Q(0),help="net unknown baseline in the parity phase")
    a.add_argument("--bias",type=Q,default=Q(0),help="additive success probability error")
    a.add_argument("--channel",type=Q,default=Q(0),help="trace distance cap during either sign exposure")
    a.add_argument("--risk",type=Q,default=Q(".01"),help="family false positive budget")
    a.add_argument("--miss",type=Q,default=Q(".05"),help="family miss budget")
    a=sub.add_parser("blind",help="plan a hidden balanced four-site phase challenge")
    a.add_argument("--tan-half",type=Q,default=Q(3,11))
    a.add_argument("--visibility",type=Q,default=Q(".98"),help="Dicke fraction in a diagonal-noise design model")
    a.add_argument("--channel",type=Q,default=Q(".001"),help="uniform trace-distance allowance")
    a.add_argument("--loss",type=Q,default=Q(".001"),help="planned additive readout loss")
    a.add_argument("--risk",type=Q,default=Q(".01"))
    a.add_argument("--miss",type=Q,default=Q(".05"))
    a=sub.add_parser("blind-setting",help="compile an ideal adaptive readout branch for the Dicke state")
    a.add_argument("--pattern",required=True,choices=("++--","+-+-","+--+"))
    a.add_argument("--outcomes",type=int,nargs=3,required=True,help="three earlier results, plus or minus one")
    a.add_argument("--tan-half",type=Q,default=Q(3,11))
    a=sub.add_parser("gradient-setting",help="compile a balanced exposure and one randomized parity analyzer")
    a.add_argument("--pattern",required=True,choices=("++--","+-+-","+--+"))
    a.add_argument("--index",type=int,required=True,help="fresh independent uniform draw from 0 to 4")
    a=sub.add_parser("echo-archive",help="reconstruct the archived room-temperature diamond scan")
    a.add_argument("directory",type=Path)
    a=sub.add_parser("tag-setting",help="compile one randomized setting from fresh uniform octal digits")
    a.add_argument("symbols",help="one digit 0 to 7 per tagged nucleus")
    a.add_argument("--signs",required=True,help="one preselected + or - per tagged nucleus")
    a.add_argument("--phase",type=int,default=0,help="preselected phase in quarter turns, 0 to 3")
    sub.add_parser("swaps",help="exact thresholds for an eight-spin spectral ambiguity")
    sub.add_parser("twins",help="thermal counterexamples to unique recovery from spectra")
    sub.add_parser("lattice",help="rebuild the complete diamond position and sensitivity proof")
    a = sub.add_parser("remeasure",help="carbon-only test of coupling 9-12 under a single arbitrary bad reading")
    a.add_argument("--lower",type=Q,required=True,help="lower limit on the true ideal dipolar magnitude in Hz")
    a.add_argument("--upper",type=Q,help="optional upper limit in Hz")
    a = sub.add_parser("moment",help="Fisher signal normalized to a measured total including spinless orbitals")
    limit=a.add_mutually_exclusive_group(required=True)
    limit.add_argument("--lower",type=Q,help="inclusive lower bound")
    limit.add_argument("--above",type=Q,help="strict lower bound")
    a.add_argument("--response",choices=("one","two","trace","star","star-box"),required=True)
    a.add_argument("--retain",type=Q,default=Q(1),help="fraction guaranteed in the numerator")
    a.add_argument("--tail",type=Q,default=Q(0),help="unseen total weight divided by seen total")
    a.add_argument("--debit",type=Q,default=Q(0),help="absolute loss before multiplying by retain")
    a = sub.add_parser("fisher",help="depth or spatial exclusion for a calibrated spin-half response")
    a.add_argument("--lower",type=Q,required=True,help="lower normalized Fisher density")
    a.add_argument("--response",choices=("one","two","trace","star","star-box"),required=True)
    a.add_argument("--triangle",action="store_true",help="assume triangular K window in docs/directions.md")
    a = sub.add_parser("energy",help="test an energy upper bound in exchange units")
    a.add_argument("geometry",choices=("ladder","square"))
    a.add_argument("--upper",type=Q,required=True)
    a.add_argument("--ratio",type=Q,help="ladder test ratio between 20/37 and 21/34")
    period=a.add_mutually_exclusive_group()
    period.add_argument("--columns",type=int,help="number of columns in a periodic ladder")
    period.add_argument("--bulk",action="store_true",help="assert the periodic bulk geometry")
    for cmd in ("dimpy","cftd"):
        a = sub.add_parser(cmd,help=f"{cmd.upper()} parameter-box prediction")
        a.add_argument("--temperature",type=Q,required=True,help="kelvin")
        a.add_argument("--dm",type=Q,default=Q(0),help="collinear DM cap in meV/bond")
        a.add_argument("--other",type=Q,default=Q(0),help="additional energy debit in meV/spin")
        if cmd=="dimpy":
            a.add_argument("--columns",type=int,help="finite even circumference, default bulk")
        else:
            a.add_argument("--j-min",type=Q,default=Q("6.17"),help="lower exchange in meV")
    a = sub.add_parser("plaquette",help="test for genuine entanglement of four adjacent spins")
    a.add_argument("--upper",type=Q,required=True,help="observable ceiling per spin")
    a.add_argument("--leg",type=Q,default=Q("3.54"),help="leg coefficient")
    a.add_argument("--rung",type=Q,default=Q("12.67"),help="rung coefficient")
    a.add_argument("--zeeman",type=Q,default=Q("9.5"),help="field coefficient")
    a = sub.add_parser("polarization",help="pair bounds from magnetometry and a spin dot product")
    a.add_argument("--lower",type=Q,required=True,help="minimum magnetization as a fraction of saturation")
    a.add_argument("--dot-upper",type=Q,help="maximum mean dot product of matched spins")
    a.add_argument("--axial",action="store_true",help="assert the reduced states commute with total Sz")
    a = sub.add_parser("bpcb",help="BPCB model concurrence lower bound")
    a.add_argument("--temperature",type=Q,required=True,help="0.35, 0.75 or 2.5 K")
    a.add_argument("--fields",nargs="+",type=Q,required=True,help="fields in tesla, 6 to 7")
    a = sub.add_parser("twists",help="anisotropic BPCB model, 0 to 0.35 K, any common twist axis")
    a.add_argument("--field",type=Q,required=True,help="field in tesla from 0 to 7")
    a.add_argument("--other",type=Q,default=Q(0),help="extra free energy debit in K per spin")
    a = sub.add_parser("saturation",help="high-field BPCB model upper bound")
    a.add_argument("--temperature",type=Q,required=True)
    a.add_argument("--field",type=Q,required=True)
    for cmd,desc in (("bridges","four-spin thermal test on an array of dimers"),
                     ("work-audit","compare a published work estimate to dimer energy floors")):
        a=sub.add_parser(cmd,help=desc)
        a.add_argument("--profile",choices=tuple(bridges.TABLE["scenarios"]),default="dispersion")
        if cmd=="bridges":
            a.add_argument("--temperature",type=Q,required=True,help="kelvin")
            a.add_argument("--width",type=Q,default=Q(0),help="extra spectral width in meV per spin")
        else:
            a.add_argument("--extra",type=Q,default=Q(0),help="additional upward work allowance in meV per spin")
    a=sub.add_parser("sweep-target",help="required normalized magnetic work on a ladder")
    a.add_argument("--temperature",type=Q,required=True,help="isotherm or bath cap, zero for a direct heat budget")
    a.add_argument("--debit",type=Q,default=Q(0),help="meV per spin")
    a.add_argument("--dm",type=Q,default=Q(0),help="collinear DM cap in meV per leg bond")
    a.add_argument("--dynamic",action="store_true",help="use the dynamic high-field energy cap")
    a.add_argument("--rungs",type=int,default=1,help="number of consecutive complete rungs")
    a = sub.add_parser("copper",help="copper nitrate bond and distillation bounds")
    a.add_argument("--error",type=Q,required=True,help="total absolute error cap on the 0.3 K fit")
    a.add_argument("--cut",type=Q,default=Q(1),help="fraction of matching crossing the cut")
    sub.add_parser("pole",help="conditional DIMPY single-mode consistency check")
    a = sub.add_parser("archive",help="replay the pinned copper nitrate data")
    a.add_argument("directory",type=Path)
    a = sub.add_parser("atlas",help="regenerate the reference results")
    a.add_argument("--archive",type=Path,help="directory with the pinned .dat files")
    return p


def dispatch(a):
    k = a.action
    if k in ("analyze","verify"):
        data = read_json(a.input)
        from .contracts import analyze_input, verify_input
        if k=="analyze":
            return analyze_input(data)
        verify_input(data,read_json(a.report))
        return {"verified":True,"scope":"exact reduction and inequalities for this input"}
    if k=="ising":
        from . import ising
        fit=next(f for f in ising.SOURCE["fits"] if Q(f["field_T"])==a.field)
        return ising.thermal(fit,a.temperature,a.sites)
    if k=="yb-pair":
        from .yb_dimer import pair
        return pair(a.temperature,a.field,a.model,a.sublattice)
    if k=="cut-family":
        from .cut import hiding
        return hiding(a.m)
    if k=="cut-target":
        from .cut import target
        from .geometry import up
        q=target(a.temperature,a.energy,a.even,a.tail,a.each-1,a.axes)
        return dict(kind="design",target_each=a.each,axes=a.axes,
                    odd_over_full_period_sum_must_exceed=up(q,9))
    if k in ("copper-scan","copper-replay"):
        from . import scan_archive as sa
        if k=="copper-replay":
            return sa.reproduce(a.archive)
        return sa.report(sa.make(sa.read(a.archive),a.gain,a.errors,a.min_width,a.bad,
                                sa.AXIS if a.one_axis else sa.TRACE,a.sample_error))
    if k=="pair-map":
        from .pair_map import query
        return query(a.temperature,a.offset,a.legs=="same")
    if k=="hot-legs":
        from .hot_legs import dimpy as warm_dimpy
        return warm_dimpy(a.temperature,a.argument)
    if k=="field-window":
        from .field_filter import plan
        return plan(a.temperature,a.field,a.rungs)
    if k=="pair-heat":
        from .pair_heat import copper
        return copper((a.temperature-a.allowance,a.temperature+a.allowance),a.profile,a.mode,a.extra)
    if k in ("copper-audit","copper-change"):
        from . import copper_series as cs,pair_change as pc
        if k=="copper-audit":
            out=cs.endpoint_audit(a.directory,a.profile,a.errors)
            if a.notebook:
                out["verified_notebook"]=cs.check_notebook((a.directory/cs.CAPS["notebook"]).read_bytes())
                _,_,y,e=cs.table(a.directory,a.errors)
                out["last_point_fixed_scale"]=cs.transcription(y[-1],e[-1],a.errors)
            return dict(out,sources=cs.CAPS["sources"])
        _,rows,_,_=cs.table(a.directory,a.errors)
        return dict(spread=pc.sensitivity(rows,a.anchor,a.absolute,a.relative,a.drift,a.identical),
                separate_decrease=pc.decrease(rows,a.anchor,a.exceptions,a.drift),
                error_multiplier=str(a.errors),sources=cs.CAPS["sources"])
    if k=="entropy":
        from .entropy_paths import limits,R
        return limits(a.lower/R,a.symmetry)
    if k=="doublets":
        from . import levels
        spec=levels.LEDGER["selenides"]
        return dict(kind="supplied level cap, separate specimens",inputs=spec,
            result=levels.analyze(Q(spec["reported_J_per_mol_K"]),a.debit,a.outside,spec["levels"],a.equivalent))
    if k=="vanadate":
        from .vanadate import LEDGER,compare
        return compare(a.temperature,Q(LEDGER["printed_end_K"]),Q(LEDGER["magnetization_fit_K"]),
                       a.cost,Q(LEDGER["reported_entropy_J_per_mol_K"]),a.debit,a.chain_fraction,a.reversal)
    if k=="echo-archive":
        from .echo_archive import reconstruct
        from .echo import study
        return dict(acquisition=reconstruct(a.directory),scan=study())
    if k=="tag-setting":
        return setting(a.symbols,a.signs,a.phase)
    if k=="register":
        return analyze_register(a.errors,a.bias,a.coordinate_errors,a.extra_angstrom,a.loss)
    if k=="assist":
        return assistance(a.lower,a.loss)
    if k=="swaps":
        from .rungs import report
        return report()
    if k=="twins":
        from .twins import report
        return report()
    if k=="lattice":
        from .lattice import reconstruct
        return reconstruct()
    if k=="valence":
        from .valence import sensitivity, OBS
        return dict(source=OBS,kind="printed summaries with a hypothetical joint error bound",
                    bounds=sensitivity(a.error,a.distance))
    if k=="order-plan":
        from .order_counts import plan
        return plan(a.target,(a.tangent,a.risk,a.miss,a.false_positive,a.operator_error,a.drift))
    if k=="order":
        from .order import first, compare
        if a.after_diagonal is None:
            return first(a.horizontal,a.vertical)
        return compare(a.horizontal,a.vertical,a.after_diagonal)
    if k=="cycle":
        from .cover import compute
        return compute(a.dimension,a.pairs,a.first,a.second)
    if k=="isotope":
        from .isotope import profile
        return profile(a.profile,a.errors,a.bias)
    if k=="blind":
        from .blind import plan, optimum
        return dict(plan=plan(a.tan_half,a.visibility,a.channel,a.loss,a.risk,a.miss),
                    ideal_optimum=optimum())
    if k=="blind-setting":
        from .blind import analyzer
        return analyzer(a.pattern,*a.outcomes,t=a.tan_half)
    if k=="gradient-setting":
        from .gradient import setting as gradient_setting
        return gradient_setting(a.pattern,a.index)
    if k=="gradient":
        from .gradient import contrast, optimum, sample_plan
        return dict(prediction=contrast(a.overlap,a.phase,a.error,a.offset,a.bias,a.channel),
                    ideal_optimum=optimum(a.overlap),
                    plan=sample_plan(a.phase,a.error,a.offset,a.bias,a.overlap,a.risk,a.miss,channel=a.channel))
    if k=="remeasure":
        from .network import remeasure
        return remeasure(a.lower,a.upper)
    if k=="moment":
        strict=a.above is not None
        return moment(a.above if strict else a.lower,a.response,strict=strict,retain=a.retain,
                      tail=a.tail,debit=a.debit)
    if k=="fisher":
        return fisher(a.lower,a.response,a.triangle)
    if k=="energy":
        if a.geometry=="square":
            if a.ratio is not None or a.columns is not None:
                raise ValueError("square needs only a dimensionless --upper")
            return plane_direct(a.upper)
        if not a.ratio:
            raise ValueError("specify --ratio for the ladder")
        if a.columns is None and not a.bulk:
            raise ValueError("specify --bulk or a finite periodic size with --columns")
        return dict(periodic_columns=a.columns or "bulk",ratio=str(a.ratio),
                    **direct(a.ratio,a.upper,a.columns))
    if k=="dimpy":
        return dimpy_row(a.temperature,a.dm,a.other,a.columns)
    if k=="cftd":
        return cftd(a.temperature,a.j_min,a.dm,a.other)
    if k=="plaquette":
        return plaquette_test(a.upper,a.leg,a.rung,a.zeeman)
    if k=="polarization":
        return polarization(a.lower,a.dot_upper,a.axial)
    if k=="bpcb":
        return bpcb_row(a.temperature,a.fields)
    if k=="twists":
        return anisotropic(a.field,a.other)
    if k=="saturation":
        return bpcb_high(a.field,a.temperature)
    if k=="copper":
        return copper_row(a.error,a.cut)
    if k=="bridges":
        return bridges.model(a.temperature,a.profile,a.width)
    if k=="work-audit":
        return bridges.work_audit(a.profile,a.extra)
    if k=="sweep-target":
        from .geometry import up
        x,b,m=threshold(a.temperature,a.debit,a.rungs,dm=a.dm,dynamic=a.dynamic)
        return dict(rungs=a.rungs,must_exceed=str(x),sufficient_above=up(x,9),
                    pressure_beta=str(b),dm_multiplier=m,dynamic=a.dynamic)
    if k=="pole":
        return pole()
    if k=="archive":
        return run_archive(a.directory,C)
    return reporting(a.archive)


def main():
    args = parser().parse_args()
    try:
        print(json.dumps(dispatch(args),indent=2,ensure_ascii=False,allow_nan=False))
    except (OSError,ValueError,TypeError,KeyError,ArithmeticError,IndexError,AttributeError) as e:
        print("quantum-ruler error:",str(e),file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
