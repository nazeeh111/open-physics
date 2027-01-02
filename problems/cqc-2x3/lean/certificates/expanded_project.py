"""Join a cumulative set of original row decisions to an exact purity bound.

This release leaves the 599-row article, geometric area and example unchanged.
No area disjointness assumption enters the count or the closed-disk proof.
The coverage statement also applies to selections that contain overlaps.
"""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import radial_project as base
import kernel_batch as k
from kernel_library import digest
from record_replay import require

FOLDER=HERE/"extended"
NS=base.ledger.NS+".ExpandedRows"
MAXIMUM=8512016523546276
HELPERS=["RadialOptimal","RadialLimit","RadialClosure"]
PAIR="ExpandedRows"
FINAL="ExpandedRelease"
PRODUCT="extended_product"


def use_current():
    """Select the advancing proof table without modifying the frozen 734 release."""
    global FOLDER,NS,PAIR,FINAL,PRODUCT
    FOLDER=HERE/"current"
    PAIR="CurrentRows"
    NS=base.ledger.NS+"."+PAIR
    FINAL="CurrentRelease"
    PRODUCT="current_product"


def parameters(rows,ids):
    require(len(rows)==1753 and ids==sorted(set(ids)) and all(0<=i<1753 for i in ids),"indices")
    selected=set(ids)
    def corner(i):
        a,b,c,d=rows[i][1]["box"]
        require(0<=a<b and 20000000<=c<d and max(c,a)<d and b*b+d*d<10**16,i)
        return a,max(c,a)
    points=[corner(i) for i in range(len(rows))]
    lower=[x*x+z*z for x,z in points]
    cutoff,index=min([(v,i) for i,v in enumerate(lower) if i not in selected]+[(MAXIMUM,1753)])
    if index<1753:
        x,z=points[index]
        owners=[j for j,(_,r,*_) in enumerate(rows) for a,b,c,d in [r["box"]]
                if a<=x<b and c<=z<d]
        require(owners==[index],"nonexclusive corner")
    inside=[i for i,v in enumerate(lower) if v<cutoff]
    require(set(inside)<=selected,"open disk")
    return dict(ids=ids,cutoff=cutoff,corner=index,inside=len(inside),
                purity=f"{10**16+cutoff}/{2*10**16}")


def shorter_rows(ids,source):
    """Use bounded proofs and strict increase for a large numerical table.

    The explicit list and the arithmetic facts are unchanged. Each
    short proof consumes exactly the matrix and disk facts it lists.
    Concatenation and lack of repeats are proved inside Lean.
    """
    require(ids==sorted(set(ids)) and ids,"nonempty finite selection")
    parts=[]
    blocks=[]
    lines=[]
    for start in range(0,len(ids),32):
        block=ids[start:start+32]
        name="block"+str(start//32)
        parts.append(name)
        content=",".join(map(str,block))
        proof="\n".join(f"  apply step {i} Checked.matrix{i} Checked.disk{i}" for i in block)
        lines.extend(proof.splitlines())
        blocks.append(f"""private theorem {name} : Good [{content}] := by
{proof}
  intro i hi
  cases hi
""")
    term=parts[-1]
    for part in reversed(parts[:-1]):
        term="concat "+part+" ("+term+")"
    a=source.index("theorem checked : Good ids")
    b=source.index("theorem size : ids.length",a)
    require([l for l in source[a:b].splitlines() if "apply step" in l]==lines,"changed row order")
    join="""theorem concat {l m : List Address} (a : Good l) (b : Good m) : Good (l ++ m) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (a i) (b i)

"""+"\n".join(blocks)+f"""
theorem checked : Good ids :=
  {term}

"""
    old="theorem distinct : ids.Nodup := by decide +kernel"
    new="""/-- A linear check of strict increase from a running lower bound. -/
noncomputable def asc : List Address → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool)
    (fun _ => true) (fun i _ recCheck k => decide (k ≤ i.val) && recCheck (i.val+1))

theorem asc_sound {l : List Address} {k : Nat} (h : asc l k = true) :
    l.Nodup ∧ ∀ i ∈ l, k ≤ i.val := by
  induction l generalizing k with
  | nil => exact ⟨List.nodup_nil, fun i hi => by cases hi⟩
  | cons a l ih =>
    change (decide (k ≤ a.val) && asc l (a.val+1)) = true at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨nd,bd⟩ := ih h.2
    have no : a ∉ l := fun ha => Nat.not_succ_le_self _ (bd a ha)
    refine ⟨List.nodup_cons.mpr ⟨no,nd⟩, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with same|belongs
    · subst i
      exact h.1
    · exact Nat.le_trans h.1 (Nat.le_trans (Nat.le_succ _) (bd i belongs))

theorem distinct : ids.Nodup := (asc_sound (l := ids) (k := 0) (by decide +kernel)).1"""
    require(source.count(old)==1,"unexpected distinctness check")
    return (source[:a]+join+source[b:]).replace(old,new)


def aggregate(ids):
    body=(base.ledger.joined(ids,PAIR).replace("def ids :","noncomputable def ids :")
            .replace("maxHeartbeats 300000000","maxHeartbeats 1300000000"))
    return shorter_rows(ids,body) if PAIR in ("CurrentRows","MoreRows") else body


def endpoint(p):
    d,i,m=p["cutoff"],p["corner"],p["inside"]
    require(1<=d<=MAXIMUM and p["purity"]==f"{10**16+d}/20000000000000000","threshold")
    remaining=1753-len(p["ids"])
    cutoff=d-1
    reports=["outstanding","disk","count","coverage"]
    obstruction=""
    necessity="  · exact Radial.Edge.necessary"
    if i!=1753:
        obstruction=f"""
theorem limit : lower {i} = {d} ∧ ({i} : Address) ∉ ids := by decide +kernel

noncomputable def sole (j : Address) : Bool :=
  let q := (Index.entry j).region
  decide ((q.left ≤ left {i} ∧ left {i} < q.right ∧
    q.low ≤ bottom {i} ∧ bottom {i} < q.high) → ({i} : Address) = j)

theorem checked_corner : (List.finRange 1753).all sole = true := by decide +kernel

theorem exposed : PrivateCorner {i} := by
  refine ⟨by decide +kernel, ?_⟩
  intro j a b c d
  have e := List.all_eq_true.mp checked_corner j (List.mem_finRange j)
  unfold sole at e
  exact (of_decide_eq_true e) ⟨a,b,c,d⟩
"""
        reports+=["limit","checked_corner","exposed"]
        necessity=f"""  · intro cover
    by_contra! hr
    apply limit.2
    apply indispensable exposed cover
    unfold Needed
    rw [limit.1]
    simpa only [Nat.cast_ofNat] using hr"""
    reports+=["sharp","classification","all_bases"]
    return f"""import CQC.{PAIR}
import CQC.RadialClosure

/-!
The arithmetic and purity assertions use the same address list.
The limiting radius is for this cover and the analytic triangle only.
-/
noncomputable section
namespace {NS}
open Radial CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 1100000000

theorem outstanding : (ids.toFinsetᶜ : Finset Address).card = {remaining} := by
  rw [Finset.card_compl, Fintype.card_fin, List.toFinset_card_of_nodup distinct, size]

theorem disk : Radial.test ids {cutoff} = true := by decide +kernel

theorem count : (Edge.keep ids {cutoff}).length = {m} := by decide +kernel

theorem coverage : CoversDisk ids {d} := by
  have cov := Edge.closed_test disk (by decide +kernel)
  have eq : (({cutoff} : ℕ) : ℝ)+1 = {d} := by norm_num
  rw [eq] at cov
  exact cov
{obstruction}
theorem sharp (r : ℝ) : CoversDisk ids r ↔ r ≤ {d} := by
  constructor
{necessity}
  · intro h x z hx hz hr
    exact coverage x z hx hz (hr.trans h)

variable {{Q R : Setting}} {{M : Mat AB}}

theorem classification (hp : paired Q R) (hs : State M)
    (h : Radial.region ids (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤ quantum M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  Radial.classification checked hp hs h

theorem all_bases (hp : paired Q R) (hs : State M)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ {p["purity"]}) :
    Radial.region ids (smallMean Q R M) (largeMean Q R M) := by
  apply Edge.state coverage hp hs
  linarith only [hq]

end {NS}

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

theorem {PRODUCT}
    {{QA RA : Matrix.unitaryGroup (Fin 2) ℂ}}
    {{QB RB : Matrix.unitaryGroup (Fin 3) ℂ}}
    {{M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ {p["purity"]}) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/10000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm := by
  have hp := paired_frames ha hb
  exact measured_product hm (Concrete.Radial.product Concrete.{PAIR}.checked hp ⟨hm,ht⟩
    (Concrete.{PAIR}.all_bases hp ⟨hm,ht⟩ hq))

end CQC.Cover.Support
"""+ "".join(f"#print axioms {NS}.{name}\n" for name in reports)+ \
        f"#print axioms CQC.Cover.Support.{PRODUCT}\n"


def make(rows,ids,dest):
    p=parameters(rows,ids)
    docs={PAIR:aggregate(ids),FINAL:endpoint(p)}
    p["sources"]={n:sha256(s.encode()).hexdigest() for n,s in docs.items()}
    (dest/"CQC").mkdir(parents=True)
    for n,body in docs.items():
        base.ledger.write(dest/"CQC"/(n+".lean"),body)
    base.ledger.write(dest/"radial.json",json.dumps(p,indent=1,sort_keys=True)+"\n")
    print("Prepared",len(ids),"paired addresses, purity",p["purity"],flush=True)


def selected(data=None):
    packet,data,add,files,caches=base.selected(FOLDER,data)
    require(set(packet["ids"])==set(data["earlier"])|set(data["pairs"]),"all completed addresses")
    previous=HERE if FOLDER==HERE/"extended" else HERE/"extended"
    prior=json.loads((previous/"radial.json").read_bytes())
    require(set(prior["ids"])<=set(packet["ids"]),"previous coverage lost")
    for name,body in [(PAIR,aggregate(packet["ids"])),(FINAL,endpoint(packet))]:
        f=FOLDER/"CQC"/(name+".lean")
        require(f.read_text()==body and packet["sources"][name]==digest(f),name)
    return packet,data,add,files,caches


def helpers(data,files):
    return [*base.ledger.readers(data,files),*HELPERS]


def prepare(dest):
    p,data,add,files,_=selected()
    base.regional_sources.prepare(dest)
    base.regional_sources.report(dest)
    base.rebuild_rows.check(dest,data)
    write_source(dest,p,data,files)


def write_source(dest,p,data,files):
    src=dest/"CQC"
    q=parameters(k.archive(dest),p["ids"])
    require(q=={n:v for n,v in p.items() if n!="sources"},"geometry regeneration")
    for n in files:
        a=data["proofs"][n]
        f=src/(n+".lean")
        base.ledger.write(f,a["source"])
        require(digest(f)==a["sha256"],n)
        k.cap_replay.validate_report(f,a["report"])
    for n in helpers(data,files):
        base.sector.put(HERE/"CQC"/(n+".lean"),src/(n+".lean"))
    for n in [PAIR,FINAL]:
        base.sector.put(FOLDER/"CQC"/(n+".lean"),src/(n+".lean"))
    record=base.graph(src,FINAL)
    require(set(files)<=set(record) and set(helpers(data,files))<=set(record),"dependency closure")
    base.ledger.write(dest/"expanded-source.sha256","".join(
        h+"  CQC/"+n+".lean\n" for n,h in sorted(record.items())))
    print("Prepared",len(record),f"modules. Build CQC.{FINAL} with Lake.")


def join(temp,pin,data=None):
    p,data,add,files,caches=selected(data)
    base.imports.install(temp,pin)
    work,lib=temp/"integration",temp/"library"
    base.link(data,files,caches,temp/"cached",work/"CQC")
    heads=base.ledger.readers(data,files)
    for n in heads:
        base.common.build(n,(HERE/"CQC"/(n+".lean")).read_text(),work,lib)
    # Check the support definitions in isolation. The numerical proofs
    # already import them, so they are dependencies of the second replay.
    # SingleTail imports RowIntervals directly. RowParts separately
    # generates one of the same equation lemmas. Replay SingleTail in
    # its own dependency environment so that both declarations must
    # be checked afresh. The auditor rejects every repeat or exclusion.
    first=[m for m in heads if m=="SingleTail"]
    rest=[m for m in heads if m!="SingleTail"]
    require(len(set(first+rest))==len(heads) and set(first+rest)==set(heads),"helper coverage")
    # For the growing selection, isolate every reader. This lets us
    # replay definitions that two unrelated readers generate independently
    # without treating a repeated declaration as an implicit success.
    groups=[[m] for m in heads] if PAIR in ("CurrentRows","MoreRows") else [first,rest]
    require(sorted(n for group in groups for n in group)==sorted(heads),"missing replay")
    for group in groups:
        if group:
            base.imports.audit(work,lib,group)
    for n in HELPERS:
        base.common.build(n,(HERE/"CQC"/(n+".lean")).read_text(),work,lib)
    for n in [PAIR,FINAL]:
        if PAIR in ("CurrentRows","MoreRows"):
            print("Compiling",n,"host MiB",k.limits(),flush=True)
        base.common.build(n,(FOLDER/"CQC"/(n+".lean")).read_text(),work,lib)
    base.imports.audit(work,lib,HELPERS+[PAIR,FINAL])
    print("Accepted",len(p["ids"]),"distinct rows together.")
    print("Purity at most",p["purity"],"including all ranks and arbitrary local frames.")
    print("Remaining rows",1753-len(p["ids"]))
    print("Strict interior",p["inside"],"threshold",p["cutoff"],"first obstruction",p["corner"])


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--current",action="store_true",help="Use current/ and the distinct CurrentRelease target")
    q=ap.add_mutually_exclusive_group(required=True)
    q.add_argument("--prepare",type=Path)
    q.add_argument("--check",action="store_true")
    q.add_argument("--join",nargs=2,metavar=("TEMP","RADIAL_LIBRARY"))
    args=ap.parse_args()
    if args.current:
        use_current()
    if args.prepare:
        prepare(args.prepare.resolve())
    elif args.join:
        join(Path(args.join[0]).resolve(),args.join[1])
    else:
        p,data,add,files,caches=selected()
        print(len(p["ids"]),"addresses.",len(files),"additional objects from",len(caches),"jobs.")
        print("No Lean compiler was run.")
