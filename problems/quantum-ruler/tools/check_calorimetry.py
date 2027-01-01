"""Cross-check pair and calorimetry exports from tools/test_atlas.mjs in Python."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import argparse
from quantum_ruler.contracts import analyze_input,verify_input
from quantum_ruler.spectra import read_json


def intervals(path):
    from quantum_ruler.interval import weight
    from quantum_ruler.geometry import down
    root=Path(__file__).resolve().parents[1]
    truth=read_json(root/"reports"/"atlas.json")["ising"]["model_results"]
    required={(row["field_T"],row["temperature_K"],n):row for row in truth
              for n in (48,100,1000,10000,100000,1000000)}
    for r in read_json(path):
        n=r['interval_sites']
        model=required.pop((r['field_T'],r['temperature_K'],n))
        w=weight(model['cost'],n)
        upper=model['biseparable_from']
        s="genuinely entangled" if w else "biseparable" if upper and n>=upper else "open"
        if (s!=r['status'] or down(w,12)!=r['genuine_weight_lower'] or
                r['pair_test']!=model['pair_test'] or
                any((str(model[key]) if model[key] is not None else None)!=r[key]
                    for key in ('through','biseparable_from','blocks_suffice'))):
            raise ArithmeticError("incorrect interval export")
    if required or len(truth)!=46:
        raise ArithmeticError("missing intervals")
    print("PASS 276 lengths, pair margins and large-integer thresholds")


def replay(data):
    kinds=Counter()
    for row in data:
        d,r=row["input"],row["result"]
        schema=d["schema"]
        kinds[schema]+=1
        a=analyze_input(d)
        verify_input(d,a)
        if schema=="qr-axis/1":
            if (list(map(Q,a["maximum_negativity"]))!=list(map(Q,r["maximum_negativity"])) or
                any(a[k]!=r[k] for k in ("cap_holds","all_original_pairs_separable"))):
                raise ArithmeticError(("completion",d,a,r))
            continue
        if schema=="qr-phase-pair/1":
            ends=[Q(r[k].replace("−","-")) for k in ("low","high")]
            if a["sign"]!=r["sign"] or ends!=list(map(Q,a["gain_scaled_contrast"])):
                raise ArithmeticError(("spatial sign",d,a,r))
            continue
        if schema=="qr-revival/1":
            if ([a["start"]["fraction_lower"],a["end"]["fraction_lower"],
                    a["matched_endpoint_fraction_lower"],a["loss_and_return_fraction_lower"]]
                    !=[r[k] for k in ("early","late","matched","loss_and_return")]):
                raise ArithmeticError(("label matching",d,a,r))
            continue
        if schema=="qr-pair-map/1":
            if a["selected"]!=r:
                raise ArithmeticError(("two-site result",d,r,a["selected"]))
            continue
        if a["status"]!=r["status"]:
            raise ArithmeticError(("status",d,r,a))
        if schema=="qr-entropy/1":
            if a["status"]!="inconsistent":
                # The browser uses a direct rational inequality for a
                # matching without a warm dot measurement. The Python
                # path bisects the more general entropy curve to 1e-10.
                for f,x in (("loss_lower","entangled_then_separable_lower"),
                            ("matching_fraction_upper","warm_entangled_weight_upper"),
                            ("matching_concurrence_upper","warm_mean_concurrence_upper"),
                            ("mean_drop_lower","mean_concurrence_decrease_lower")):
                    if abs(Q(r[f])-Q(a["matching"][x]))>Q(2,10**10):
                        raise ArithmeticError((d,f,r[f],a["matching"][x]))
                for f,x in (("path_per_spin_upper","maximum_path_forest_edges_per_spin"),
                            ("path_concurrence_upper","maximum_path_forest_concurrence_per_spin")):
                    if abs(Q(r[f])-Q(a[x]))>Q(2,10**10):
                        raise ArithmeticError((d,f,r[f],a[x]))
        else:
            for key,value in r.items():
                if key in ("input","scope"):
                    continue
                if a[key]!=value:
                    raise ArithmeticError((d,key,a[key],value))
    if len(kinds)!=14 or min(kinds.values())<20:
        raise ValueError("incomplete browser cross-check")
    print("PASS",sum(kinds.values()),"browser records against Python",dict(kinds))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("json",type=Path,help="atlas-caloric.json from the DOM checks")
    file=parser.parse_args().json
    replay(read_json(file))
    intervals(file.with_name("atlas-ising.json"))
