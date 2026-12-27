import CQC.LastTests
import CQC.TileLeaves

/-! An interval proof on the conditional qubit coordinate may use different
subdivisions for the two orders. Both rectangle coordinates and this third
coordinate must be represented at the same point. -/

namespace CQC.Cover.Boxes.Recorded.Sweep
open CQC.Cover.Grid CQC.Cover.Vertical

inductive Line (α : Type) where
  | piece (rule : α)
  | cut (left right : Line α)

namespace Line
variable {α : Type}

def verify (p : α → I → Bool) : Line α → I → Bool
  | .piece a, i => p a i
  | .cut l r, i => verify p l i.firstHalf && verify p r i.lastHalf

theorem sound {p : α → I → Bool} {s : Line α} {i : I} {x : ℝ}
    (ok : verify p s i = true) (hx : i.Has x) :
    ∃ a j, p a j = true ∧ j.Has x := by
  induction s generalizing i with
  | piece a => exact ⟨a,i,ok,hx⟩
  | cut l r hl hr =>
    rw [verify,Bool.and_eq_true] at ok
    exact hx.halves.elim (hl ok.1) (hr ok.2)

end Line

noncomputable def shape (r : Entry) (rev : Bool) (u v : ℝ) : Shape :=
  let p := r.atParam u v
  let x := r.x u
  let z := r.z v
  match r.kind with
  | .bounded =>
    if rev then (boundedPlan p (2-p 0) 30).model z x
    else (boundedPlan p (p 0) 6).model x z
  | .tail => (tailTrial p x z).model z x
  | .unrestricted =>
    if rev then (secondTrial p x z).model z x
    else (firstTrial p x z (r.freeAtom u v)).model x z

def Covers (S : Shape) :=
  ∀ x y : ℝ, x^2+S.Z^2*y^2 < 1 → 0 ≤ S.E x y

theorem covers_iff (r : Entry) (u v : ℝ) :
    r.Supports u v ↔ Covers (shape r true u v) ∧
      (r.kind ≠ .tail → Covers (shape r false u v)) := by
  dsimp only [Entry.Supports,shape]
  cases h : r.kind with
  | bounded =>
    exact ⟨fun H => ⟨H.2,fun _ => H.1⟩,fun H => ⟨H.2 (by intro e; cases e),H.1⟩⟩
  | tail =>
    exact ⟨fun H => ⟨H,fun h' => (h' rfl).elim⟩,fun H => H.1⟩
  | unrestricted =>
    exact ⟨fun H => ⟨H.2,fun _ => H.1⟩,fun H => ⟨H.2 (by intro e; cases e),H.1⟩⟩

def Sound {α : Type} (r : Entry) (rev : Bool) (p : α → J → J → Leaf → I → Bool) :=
  ∀ tag X Y L i, p tag X Y L i = true →
    ∀ u v w x y, v ∈ Set.Icc (0:ℝ) 1 → X.Has w u → Y.Has w v →
      L.Contains r u v w → i.Has x → (J.zVar i).Has w x →
      0 < r.x u → r.x u ≤ r.z v → (r.x u)^2+(r.z v)^2 < 1 →
      x^2+(shape r rev u v).Z^2*y^2 < 1 → 0 ≤ (shape r rev u v).E x y

variable {α : Type} {r : Entry} {rev : Bool} {p : α → J → J → Leaf → I → Bool}

def sweep (r : Entry) (p : α → J → J → Leaf → I → Bool) (cert : Cuts (Line α)) :=
  cert.verify fun line a b => line.verify (fun tag => p tag (J.xVar a) (J.yVar b) (r.leaf a b)) (I.sym unit)

theorem checked {cert : Cuts (Line α)} (rule : Sound r rev p)
    (ok : sweep r p cert = true) :
    r.Throughout (fun e u v => Covers (shape e rev u v)) := by
  intro u hu v hv hx hz hd x y hy
  have h0 : I.zeroOne.Has u := by simpa only [I.zeroOne,I.Has,val_zero,val_unit,Set.mem_Icc] using hu
  have h1 : I.zeroOne.Has v := by simpa only [I.zeroOne,I.Has,val_zero,val_unit,Set.mem_Icc] using hv
  have h2 : (I.sym unit).Has x := by
    apply I.has_sym
    rw [val_unit]
    apply (sq_le_sq₀ (abs_nonneg x) zero_le_one).mp
    rw [sq_abs,one_pow]
    exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans hy.le
  let P := fun line a b => Line.verify (fun tag => p tag (J.xVar a) (J.yVar b) (r.leaf a b)) line (I.sym unit)
  have hq : Cuts.run P cert I.zeroOne I.zeroOne = true := ok
  have use : ∃ line a b, P line a b = true ∧ a.Has u ∧ b.Has v :=
    Cuts.sound (P := fun u v => ∃ line a b, P line a b = true ∧ a.Has u ∧ b.Has v)
      (fun t a b h _ _ h₁ h₂ => ⟨t,a,b,h,h₁,h₂⟩) hq h0 h1
  obtain ⟨l,a,b,good,ha,hb⟩ := use
  obtain ⟨t,i,ht,hi⟩ := Line.sound (p := fun tag => p tag (J.xVar a) (J.yVar b) (r.leaf a b)) (s := l) good h2
  obtain ⟨w,hw,ha',hb',hi'⟩ := J.coordinates ha hb hi
  exact rule t _ _ _ i ht u v w x y hv ha' hb' (r.leaf_ok hw ha' hb') hi hi' hx hz hd hy

theorem combine {q : α → J → J → Leaf → I → Bool} {left right : Cuts (Line α)}
    (back : Sound r true p) (ok : sweep r p right = true)
    (front : r.kind ≠ .tail → Sound r false q ∧ sweep r q left = true) :
    r.Throughout Entry.Supports := by
  intro u hu v hv hx hz hd
  refine (covers_iff r u v).mpr ⟨checked back ok u hu v hv hx hz hd, fun h => ?_⟩
  exact checked (front h).1 (front h).2 u hu v hv hx hz hd

end CQC.Cover.Boxes.Recorded.Sweep
