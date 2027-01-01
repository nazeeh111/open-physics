"""Generate the monochrome diagram comparing the two certified ranges."""
import argparse
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"docs"/"two-ranges.svg"


def figure():
    record=json.loads((ROOT/"reports"/"pair-map.json").read_text())
    h=record["rectangle_columns_lower"]
    if (record["temperature_K"]!="7/100" or h!=193 or
        record["selected"]["status"]!="separable" or
        record["graph"]!="nearest neighbors only, every edge entangled"):
        raise ArithmeticError("figure needs the zero-field pair-map certificate")
    parts=['''<svg xmlns="http://www.w3.org/2000/svg" width="1020" height="282" viewBox="0 0 1020 282" role="img" aria-labelledby="title caption">
<title id="title">Two ranges of entanglement at 70 mK</title>
<desc id="caption">In the ideal zero-field spin ladder only nearest neighbors are entangled as pairs. Every pure ensemble needs positive weight on a factor spanning 193 consecutive complete rungs. The two drawings are schematic.</desc>
<rect width="1020" height="282" fill="white"/>
<g font-family="Georgia, Times New Roman, serif" fill="#111" text-anchor="middle">
<path d="M510 23V259" stroke="#aaa"/>
<g font-size="32">
<text x="255" y="52">One bond</text>
<text x="765" y="52">At least 193 rungs</text>
</g>
<g font-size="19">
<text x="255" y="82">Range of entangled pairs</text>
<text x="765" y="82">Span required of a single factor</text>
</g>''']
    parts.append('<path d="M60 123H450 M60 181H450" stroke="black" stroke-width="2"/>')
    for i in range(11):
        x=60+i*39
        parts.append(f'<path d="M{x} 123V181" stroke="black" stroke-width="2"/>')
        parts.extend(f'<circle cx="{x}" cy="{y}" r="5.4"/>' for y in (123,181))
    for x,y in ((99,123),(411,181)):
        parts.append(f'<circle cx="{x}" cy="{y}" r="11.5" fill="none" stroke="black" stroke-width="2.1"/>')
    parts.append('<rect x="550" y="105" width="430" height="94" stroke="#111" stroke-width="2.1" fill="none"/>')
    for y in (123,181):
        for x in (570,609,648,687,726,804,843,882,921,960):
            parts.append(f'<circle cx="{x}" cy="{y}" r="5.4"/>')
        for x in (754,765,776):
            parts.append(f'<circle cx="{x}" cy="{y}" r="2"/>')
    parts.append('''<g font-size="19">
<text x="255" y="235">Discard the other spins.</text>
<text x="255" y="259">The circled pair is separable.</text>
<text x="765" y="235">Keep the whole state.</text>
<text x="765" y="259">The required group includes at least 386 spins.</text>
</g></g></svg>''')
    return "\n".join(parts)+"\n"


def plateau():
    """Figure as a function of an assumed tolerance, with no fictitious points."""
    from fractions import Fraction
    atlas=json.loads((ROOT/"reports"/"atlas.json").read_text())
    rows=atlas["plateau"]["limits"][:5]
    if any(r["group"]!="uniform" for r in rows):
        raise ArithmeticError("common exchange calculation needed")
    controls=atlas["plateau"]["design"]
    main=rows[2]
    if (controls["magnetization_upper"]!=".03" or main["width_K"]!=".5"
            or controls["reference_field_T"]!="6.4"):
        raise ArithmeticError("BPCB settings changed")
    percent=lambda x: format((Fraction(x)*10000//1)/100,'.2f')+'%'
    values=[(r["width_K"],percent(r["entangled_rung_fraction_lower"])) for r in rows]
    parts=["""<svg xmlns="http://www.w3.org/2000/svg" width="1020" height="318" viewBox="0 0 1020 318" role="img" aria-labelledby="title caption">
<title id="title">One magnetization bound in BPCB</title>
<desc id="caption">At 6.4 tesla, cap the response at three percent of saturation. Under the common exchange hypotheses, the minimum entangled fraction falls as the allowed width of omitted interactions grows. The values are sensitivity calculations.</desc>
<rect width="1020" height="318" fill="white"/>
<g font-family="Georgia, Times New Roman, serif" fill="#141414">
<text x="34" y="44" font-size="26">Entangled rungs required</text>
<text x="34" y="76" font-size="19">Response capped at 3% of saturation</text>
<text x="34" y="163" font-size="68">"""+values[2][1]+"""</text>
<text x="34" y="202" font-size="20">at an energy allowance of 0.5 K per rung</text>
<path d="M34 232 H388 M430 27 V289" stroke="#bbb" fill="none"/>
<text x="34" y="266" font-size="19">BPCB, 6.4 T · Conditional bound</text>
<text x="476" y="44" font-size="23">How omitted interactions affect the bound</text>
<text x="476" y="79" font-size="17">Width per rung</text>
<text x="981" y="79" font-size="17" text-anchor="end">Entangled fraction, at least</text>"""]
    for i,(width,val) in enumerate(values):
        y=110+i*41
        weight='bold' if i==2 else 'normal'
        length=float(Fraction(rows[i]["entangled_rung_fraction_lower"]))*508
        x=574
        parts.append(f'<g font-size="20" font-weight="{weight}"><text x="476" y="{y+6}">{float(width):.1f} K</text>'
                     f'<rect x="{x}" y="{y-6}" width="{length:.2f}" height="12" fill="{"#111" if i==2 else "#717171"}"/>'
                     f'<text x="981" y="{y+6}" text-anchor="end">{val}</text></g>')
    return "\n".join(parts)+"\n</g></svg>\n"


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    field=OUT.with_name("plateau.svg")
    if parser.parse_args().write:
        OUT.write_text(figure())
        field.write_text(plateau())
    if field.read_text()!=plateau():
        raise ArithmeticError("stale magnetization figure")
    if OUT.read_text()!=figure():
        raise ArithmeticError("stale ladder figure")
    print("PASS spatial and field figures with source reports")
