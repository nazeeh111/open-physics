"""Occupation-normalized Fisher tests on a lattice of spinful orbitals.

S^2 is 3/4 times the projector on the spin doublet. All spinless sectors
are retained, including empty and doubly occupied local electronic states.
"""
from fractions import Fraction as Q

from .directions import sensor, size_cap
from .geometry import down
from .spectra import _MISSING, require_report, same_json
from .spectra import _keys, number


def depth(lower, strict, response):
    """Least factor size not excluded by a lower bound on the ratio.

    A doublet in a site with additional spinless degrees of freedom can have
    less than unit weight. Use the mixed singleton upper bound, even on site.
    """
    if type(lower) is not Q or lower < 0 or type(strict) is not bool:
        raise ValueError("expected a nonnegative rational and a strictness flag")
    responses = sensor(response)
    # This upper endpoint has cap strictly above lower, including strict equality.
    lo,hi = 0, 2+int(3*lower)
    while hi-lo>1:
        mid = (hi+lo)//2
        ceiling = size_cap(mid,responses,True)
        if lower>ceiling or (strict and lower==ceiling):
            lo=mid
        else:
            hi=mid
    return hi


def moment(value, response, *, strict=False, retain=Q(1), tail=Q(0), debit=Q(0)):
    """Lower bound on thermal Fisher density per mean spin-doublet occupation.

    The input is in units that set the observed integrated moment to 1/4.
    retain and debit bound the numerator, tail the extra denominator.
    """
    if (any(type(q) is not Q or q<0 for q in (value,retain,tail,debit))
            or retain>1 or type(strict) is not bool):
        raise ValueError("nonnegative rational inputs, retain at most one and a Boolean strict flag required")
    lower = max(Q(0),value-debit)*retain/(1+tail)
    open_end = strict and retain>0 and value>=debit
    k=depth(lower,open_end,response)
    weights=sensor(response)
    result = dict(reported_bound=str(value),reported_strict=strict,
                  response=response,retain=str(retain),tail=str(tail),debit=str(debit),
                  ratio_lower=str(lower),ratio_strict=open_end,depth_lower=k,
                  previous_cap=str(size_cap(k-1,weights,True)) if k>1 else None,
                  next_cap=str(size_cap(k,weights,True)),
                  scope="site factors, spin doublet plus spin-zero sectors",
                  chain_span_steps_if_dephased=k-1)
    if k>1:
        previous = size_cap(k-1,weights,True)
        threshold=max(Q(0),value-debit)*retain/previous-1
        result["tail_boundary_for_this_depth"]=str(threshold)
        result["includes_boundary"]=open_end
    return result


def moment_report(data, supplied=_MISSING):
    """Check the measurement conventions as declarations, then recompute."""
    if supplied is not _MISSING:
        require_report(supplied)
    from hashlib import sha256
    import json
    _keys(data,("schema","kind","source","normalization","state","response",
                "lower","strict","retain","tail","debit","assumptions"))
    if (data["schema"]!="qr-moment/1" or data["state"]!="thermal-spin-orbital"
            or data["normalization"]!="observed-zone-average-quarter"
            or data["kind"] not in ("measurement","fit","design","simulation")
            or not all(isinstance(data[k],str) and data[k].strip()
                       for k in ("assumptions","source"))):
        raise ValueError("expected the spin-orbital, common-gain measurement conventions")
    result=moment(number(data["lower"]),data["response"],strict=data["strict"],
                  retain=number(data["retain"]),tail=number(data["tail"]),
                  debit=number(data["debit"]))
    result.update(source=data["source"],kind=data["kind"],
                  assumptions=data["assumptions"],
                  input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
                  claim="full separability across sites",
                  status="excluded" if result["depth_lower"]>1 else "unresolved")
    if supplied is not _MISSING and not same_json(result,supplied):
        raise ValueError("moment certificate mismatch")
    return result


def study(cfg):
    """Two reported strict thresholds, with separate numerator and total-weight budgets."""
    rows=[]
    for temperature,value in cfg["nqfi_above"]:
        for keep,tail,loss in cfg["sensitivity"]:
            cases=[moment(Q(value),response,strict=True,retain=Q(keep),tail=Q(tail),
                          debit=Q(loss)) for response in ("one","two","trace")]
            for r in cases:
                r["span_nm_if_one_chain"]=down(Q(cfg['nominal_step_angstrom'])*(r[
                    'chain_span_steps_if_dephased'])/10,3)
            rows.append(dict(temperature_K=temperature,retain=keep,tail=tail,debit=loss,bounds=cases))
    return dict(kind="reported RIXS threshold sensitivity",settings=cfg["nqfi_above"],
                sensitivity=cfg["sensitivity"],rows=rows)
