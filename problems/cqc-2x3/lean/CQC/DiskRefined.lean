import CQC.DiskTighter
import CQC.DiskRead

/-! Check a certificate with sharper one-sided errors at the contact.
The mixed leaves use the original interval tests. Refining the contact
table affects neither the requested disk nor any of the power series
used at variable horizontal arguments. -/
namespace CQC.Cover.Boxes.Recorded.Sweep.Refined
open CQC.Cover.Grid CQC.Cover.Vertical CQC.Cover.Vertical.Arithmetic

def onSeed (t : Ticket) (d : Seed) (i : I) :=
  d.ready && t.probe.check (d.tight t.order) i

theorem accepted {t : Ticket} {d : Seed} {i : I} {w : Point} {S : Shape} {x y : ℝ}
    (h : onSeed t d i = true) (e : d.Has w S) (hi : i.Has x)
    (hu : (J.zVar i).Has w x) (hz : 0 < S.Z) (hd : x^2+S.Z^2*y^2 < 1) :
    0 ≤ S.E x y := by
  rw [onSeed,Bool.and_eq_true] at h
  exact t.probe.sound _ _ h.2 w S x y (e.tight_frame h.1 t.order) hi hu hz hd

def branch (r : Entry) (rev : Bool) (tag : Ticket) (X Y : J) (L : Leaf) (i : I) :=
  onSeed tag (choose r rev X Y L) i

variable {r : Entry} {rev : Bool} {c : Cell Ticket}

set_option maxHeartbeats 900000 in
theorem from_seed (rows : r.kind = .unrestricted → Fifth.twoRows r = true) (rev : Bool) :
    Sound r rev (branch r rev) := by
  intro t X Y L i h u v w x y hv hX hY e hi hu hx hxz hd hy
  have hz := hx.trans_le hxz
  have ht : r.z v < 1 := by
    nlinarith only [hd,sq_nonneg (r.x u),sq_nonneg (r.z v-1)]
  dsimp only [branch,choose] at h
  dsimp only [shape] at hy ⊢
  cases hk : r.kind with
  | bounded =>
    rw [hk] at h hy
    cases rev
    · have k := ordinary_has e e.x e.z (e.p 0) 6
      apply cleared_ok _ _ hz
      exact accepted (t := t) (i := i) (y := y) h k hi hu hz hy
    have k := ordinary_has e e.z e.x ((two_ok _).sub (e.p 0)) 30
    apply cleared_ok _ _ hx
    exact accepted (t := t) (i := i) (y := y) h k hi hu hx hy
  | tail =>
    rw [hk] at h hy
    exact accepted (t := t) (i := i) (y := y) h (tail_has e hx) hi hu hx hy
  | unrestricted =>
    rw [hk] at h hy
    cases rev
    · have k := free_has e hX hY hv (rows hk) hz.le ht
      exact free_transfer hz ht _ _ (accepted (t := t) (i := i) (y := y) h k hi hu hz hy)
    exact accepted (t := t) (i := i) (y := y) h (second_has e hx) hi hu hx hy

def make (r : Entry) (rev : Bool) (a b : I) (n : ℕ) : Cell.Memo :=
  let d := choose r rev (J.xVar a) (J.yVar b) (r.leaf a b)
  ⟨d,n,d.tight n⟩

def evaluate (r : Entry) (rev : Bool) : Cell Ticket → I → I → I → Cell.Memo → Bool
  | .leaf t, _, _, i, m =>
    m.seed.ready && t.probe.check
      (if t.order = m.order then m.frame else m.seed.tight t.order) i
  | .first l h, a, b, i, _ =>
    evaluate r rev l a.firstHalf b i (make r rev a.firstHalf b l.hint) &&
    evaluate r rev h a.lastHalf b i (make r rev a.lastHalf b h.hint)
  | .second l h, a, b, i, _ =>
    evaluate r rev l a b.firstHalf i (make r rev a b.firstHalf l.hint) &&
    evaluate r rev h a b.lastHalf i (make r rev a b.lastHalf h.hint)
  | .line l h, a, b, i, m =>
    evaluate r rev l a b i.firstHalf m && evaluate r rev h a b i.lastHalf m

theorem equivalent (r : Entry) (rev : Bool) (c : Cell Ticket) (a b i : I) (n : ℕ) :
    evaluate r rev c a b i (make r rev a b n) =
      c.run (fun t x y => branch r rev t (J.xVar x) (J.yVar y) (r.leaf x y)) a b i := by
  induction c generalizing a b i n with
  | leaf t =>
    by_cases e : t.order = n
    · subst n
      simp only [evaluate,make,↓reduceIte,Cell.run,branch,onSeed]
    · simp only [evaluate,make,e,↓reduceIte,Cell.run,branch,onSeed]
  | first l h hl hh | second l h hl hh | line l h hl hh =>
    rw [evaluate,Cell.run,hl,hh]

def test (r : Entry) (rev : Bool) (c : Cell Ticket) :=
  evaluate r rev c I.zeroOne I.zeroOne (I.sym unit)
    (make r rev I.zeroOne I.zeroOne c.hint)

theorem checked (rows : r.kind = .unrestricted → Fifth.twoRows r = true)
    (ok : test r rev c = true) :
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
  unfold test at ok
  rw [equivalent] at ok
  obtain ⟨t,a,b,i,ht,ha,hb,hi⟩ := Cell.sound ok h0 h1 h2
  obtain ⟨w,hw,ha',hb',hi'⟩ := J.coordinates ha hb hi
  exact from_seed rows rev t _ _ _ i ht u v w x y hv ha' hb'
    (r.leaf_ok hw ha' hb') hi hi' hx hz hd hy

def readTest (r : Entry) (rev : Bool) (s : String) : Bool :=
  match Input.read s with
  | some t => test r rev t
  | none => false

theorem read_ok {s : String} (rows : r.kind = .unrestricted → Fifth.twoRows r = true)
    (h : readTest r rev s = true) :
    r.Throughout (fun e u v => Covers (shape e rev u v)) := by
  unfold readTest at h
  split at h
  · exact checked rows h
  contradiction

end CQC.Cover.Boxes.Recorded.Sweep.Refined
