"""Make the exact lists used by the radial theorem. No decision is trusted.

The Lean source tests both the claimed disk and the first obstruction to
a larger radius from this list. Compare with an independent enumeration
of rectangle endpoints before emitting the source.
"""
from fractions import Fraction
from pathlib import Path
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import row_snapshot as ledger
import interval_build
from record_replay import require

N = 10**8
NS = ledger.NS
BANDS = [(22641509,40000000), (19500000,60000000), (16000000,68000000),
         (15000000,78000000), (12000000,83000000), (9000000,88000000)]


def parameters(rows, ids, target):
    """The closest possible point satisfies z >= max(left, bottom)."""
    require(len(rows) == 1753 and ids == sorted(set(ids)), "indices")
    other = sorted(set(range(1753)) - set(ids))
    require(other and all(0 <= i < 1753 for i in ids), "partial selection")
    def rect(i):
        return rows[i][1]["box"]
    def lower(i):
        a,b,c,d = rect(i)
        require(0 <= a < b <= N and 0 <= c < d <= N, i)
        return a*a + max(a,c)**2
    k,i = min((lower(i),i) for i in other)
    require(0 < k <= 851*N*N//1000, "use direct theorem in the exterior")
    require(Fraction(1,2) < target <= Fraction(1,2)+Fraction(k-1,2*N*N), "claimed purity")
    all_u = set(range(1272,1753)) <= set(ids)
    for u,v in BANDS:
        if all_u:
            require(all(rect(i)[0] >= u or rect(i)[2] >= v for i in other), "band")
    return k,i,all_u


def control(ids,k,i,all_u):
    """Geometric test, including the first omitted row as a negative control."""
    names = ",".join(map(str,ids))
    extra = ""
    tests = ["disk", "limit", "fails"]
    if all_u:
        extra = "\ntheorem strips : Radial.bandTest ids = true := by decide +kernel\n"
        tests.append("strips")
    ns = NS+".Selected"
    return f"""import CQC.RadialBands

/-!
All distances here are squared distances multiplied by 10^16.
The negative result is for the geometric selection test only.
It says nothing about the sign of the entropy gap.
-/
noncomputable section
namespace {ns}
set_option maxRecDepth 131072
set_option maxHeartbeats 450000000

noncomputable def ids : List Address := [{names}]

theorem disk : Radial.test ids {k-1} = true := by decide +kernel

theorem limit : Radial.lower {i} = {k} ∧ ({i} : Address) ∉ ids := by decide +kernel

theorem fails : Radial.test ids {k} = false := by decide +kernel
{extra}
end {ns}
"""+"".join(f"#print axioms {ns}.{name}\n" for name in tests)


def release(ids,k,i,all_u,target):
    p,q = target.numerator,target.denominator
    ns=NS+".Selected"
    imports = "import CQC.CheckedSelection\nimport CQC.RadialPhysical\nimport CQC.RadialArea\n"
    extra = ""
    tests = ["coincide", "actual", "outstanding", "permitted", "classified", "weighted", "loss", "regional_gap", "for_all_bases"]
    if all_u:
        imports += "import CQC.ClosedRows1272To1753\n"
        tests += ["all_U", "in_band", "product_in_band"]
        extra = """
theorem all_U : Segment 1272 1753 := rows1272to1753

theorem in_band (p : ℕ × ℕ) (h : p ∈ Radial.bands)
    (hx : smallMean Q R M ≤ Geometry.coord p.1)
    (hz : largeMean Q R M ≤ Geometry.coord p.2) :
    Radial.region ids (smallMean Q R M) (largeMean Q R M) :=
  Radial.band strips h (mean_order Q R M).1 (mean_order Q R M).2 hx hz

theorem product_in_band (hp : paired Q R) (hs : State M)
    (p : ℕ × ℕ) (h : p ∈ Radial.bands)
    (hx : smallMean Q R M ≤ Geometry.coord p.1)
    (hz : largeMean Q R M ≤ Geometry.coord p.2) :
    1/10000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M :=
  Radial.product actual hp hs (in_band p h hx hz)
"""
    return imports+f"""
/-!
Join the two numerical decisions at each selected address, the
geometric check of the complement and the all-rank entropy estimate.
The statement at the end has no finite verification hypothesis.
-/
noncomputable section
namespace {ns}
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

theorem coincide : ids = CheckedSelection.ids := rfl

theorem actual : ∀ i ∈ ids, row i = true := CheckedSelection.checked

theorem outstanding : (ids.toFinsetᶜ : Finset Address).card = {1753-len(ids)} := by
  rw [coincide, Finset.card_compl, Fintype.card_fin,
    List.toFinset_card_of_nodup CheckedSelection.distinct, CheckedSelection.size]

theorem permitted : ({p}:ℝ)/{q} ≤ 1/2 + (({k-1} : ℕ) : ℝ)/20000000000000000 := by norm_num

variable {{Q R : Setting}} {{M : Mat AB}}

theorem classified (hp : paired Q R) (hs : State M)
    (h : Radial.region ids (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤ quantum M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  Radial.classification actual hp hs h

theorem weighted (hp : paired Q R) (hs : State M)
    (h : Radial.region ids (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * CQC.Cover.Rigidity.weightedBits Q R M ≤ defect Q R M :=
  CQC.Cover.Rigidity.weighted_gap hs (by norm_num) (classified hp hs h).1

theorem loss (hp : paired Q R) (hs : State M)
    (h : Radial.region ids (smallMean Q R M) (largeMean Q R M)) :
    let t := 1/400000000 * smallMean Q R M ^ 2 * (1 - largeMean Q R M ^ 2)
    t / (1+t) * quantum M ≤ defect Q R M := by
  have hz : largeMean Q R M ≤ 1 := by
    nlinarith only [Bloch.mean_bound hp.1 hs, sq_nonneg (smallMean Q R M)]
  exact CQC.Cover.Relative.uniform hs (by norm_num) (mean_order Q R M).1 hz
    le_rfl le_rfl (classified hp hs h).1

theorem regional_gap (hp : paired Q R) (hs : State M)
    (h : Radial.region ids (smallMean Q R M) (largeMean Q R M)) :
    1/10000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M :=
  Radial.product actual hp hs h

theorem for_all_bases (hp : paired Q R) (hs : State M)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ {p}/{q}) :
    Radial.region ids (smallMean Q R M) (largeMean Q R M) :=
  Radial.purity disk (by decide +kernel) hp hs (hq.trans permitted)
{extra}
end {ns}

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

theorem checked_product
    {{QA RA : Matrix.unitaryGroup (Fin 2) ℂ}}
    {{QB RB : Matrix.unitaryGroup (Fin 3) ℂ}}
    {{M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ {p}/{q}) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/10000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  radial_product (QA := QA) (RA := RA) (QB := QB) (RB := RB)
    Concrete.Selected.actual Concrete.Selected.disk (by decide +kernel)
    ha hb hm ht (hq.trans Concrete.Selected.permitted)

end CQC.Cover.Support
""" + "".join(f"#print axioms {ns}.{name}\n" for name in tests) + \
        "#print axioms CQC.Cover.Support.checked_product\n"


def projection(rows,ids):
    """Expose the actual integer windows before computing clipped areas."""
    from itertools import combinations
    q=[rows[i][1]["box"] for i in ids]
    require(all(0<=l<r and N//5<=b<t and r*r+t*t<N*N for l,r,b,t in q),
            "sector or square")
    require(all(r<=l1 or r1<=l or t<=b1 or t1<=b
                for (l,r,b,t),(l1,r1,b1,t1) in combinations(q,2)), "overlap")
    # Trapezoids, split at both endpoints of the clipped ramp.
    area=0
    for l,r,b,t in q:
        cuts=sorted({l,r}|{u for u in (b,t) if l<u<r})
        heights=[max(0,t-max(b,u)) for u in cuts]
        area+=sum((v-u)*(x+y) for u,v,x,y in zip(cuts,cuts[1:],heights,heights[1:]))
    require(area>0,"total")
    # The inner triangle contributes 1/50. Use pi < 22/7 for the comparison.
    rates=[Fraction(1,2),Fraction(3,7),Fraction(2,5),Fraction(3,8),Fraction(9,25),Fraction(1,3),Fraction(3,10),Fraction(1,4)]
    rate=next(v for v in rates if 14*(area+N*N//25)>11*v*N*N)
    a,b=rate.numerator,rate.denominator
    boxes=",\n   ".join(f"⟨{l},{r},{u},{v}⟩" for l,r,u,v in q)
    cut=",".join(str(i) for i,p in zip(ids,q,strict=True) if p[1]>p[2])
    return f"""import CQC.Projected
import CQC.RadialSelection

/-!
Check the geometry of the same address list as in the entropy proof.
Doubled area in units of 10⁻¹⁶ accounts for a cut by the diagonal.
The integer comparison includes the small triangle. Its translation
to a fraction of a circular sector uses π < 22/7 in the paper.
-/
noncomputable section
namespace {NS}.Selected
set_option maxRecDepth 131072
set_option maxHeartbeats 900000000

noncomputable def windows : List Projected.Box :=
  [{boxes}]

theorem endpoints : ids.map Projected.window = windows := by decide +kernel

theorem contained : ∀ z ∈ windows, Projected.valid z = true ∧ 20000000 ≤ z.b := by
  decide +kernel

theorem disjoint : windows.Pairwise (fun p q => Projected.separate p q = true) := by
  decide +kernel

theorem crossed : (ids.filter fun i =>
    decide ((Projected.window i).b < (Projected.window i).r)) = [{cut}] := by
  decide +kernel

theorem total : (windows.map Projected.twice).sum = {area} := by decide +kernel

theorem proportion :
    11 * {a} * 100000000^2 <
    14 * {b} * ((windows.map Projected.twice).sum + 100000000^2 / 25) := by
  rw [total]
  decide +kernel

end {NS}.Selected
"""+ "".join(f"#print axioms {NS}.Selected.{tag}\n" for tag in
             ["endpoints","contained","disjoint","crossed","total","proportion"])


def aggregate(ids):
    # Keep the numerical proof in the kernel. No native implementation of
    # the list is needed, including for the independent declaration replay.
    return ledger.joined(ids,"CheckedSelection").replace("def ids :","noncomputable def ids :")


def sources(rows, ids, target):
    k,i,all_u=parameters(rows,ids,target)
    out={"RadialSelection":control(ids,k,i,all_u),
         "RadialArea":projection(rows,ids),
         "CheckedSelection":aggregate(ids)}
    if all_u:
        name,body=interval_build.join(1272,1753)
        out[name]=body.replace("maxHeartbeats 32000000","maxHeartbeats 200000000")
    out["RadialRelease"]=release(ids,k,i,all_u,target)
    return out
