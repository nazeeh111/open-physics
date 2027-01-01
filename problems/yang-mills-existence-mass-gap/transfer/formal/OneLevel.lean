import Refinement
import WindowAcceptance

/-! A fixed first observation level. Resolvents and matrix positivity
are conclusions, with the reflected estimates and matching as inputs. -/
noncomputable section
open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap
open YangMills.Transfer YangMills.Ratios YangMills.Bridge
open YangMills.Refinement
namespace Challenge
open YangMills.Window
variable {Z I : Type*} [TopologicalSpace Z] {V : Z → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℂ (V z)]
  [∀ z, CompleteSpace (V z)]

theorem one_level (L : Average Z) (W : ∀ z, Heat (V z))
    (H : ∀ z, Hamiltonian (V z)) (word : ∀ z, I → V z)
    (s h r : ℝ) (hs : 0 < s) (hh : 0 < h)
    (hr : 0 < r) (hr1 : r < 1)
    (law : ∀ z, related (W z) (H z))
    (hd : ∀ z, Dense (Submodule.span ℂ (Set.range (word z)) : Set (V z)))
    (ct0 : ∀ i, Continuous (fun z => diagonal (W z) (word z i) s h 0))
    (ct : ∀ i n, Continuous (differenceAt W word s h i n))
    (X : ℕ → Set (ℕ → ℝ)) (q : ℕ → ℝ) (levels : Levels X q)
    (fit : ∀ i, Matches X q r (fun j => L.val (differenceAt W word s h i j)))
    (z : Z) :
    physicalTest (W z) Set.univ s h r ∧
      ∀ a : ℝ, 0 < a → a < -Real.log r/h → inverseAt (H z) (a:ℂ) := by
  have sign : ThreeTime (W z) Set.univ s h r := by
    apply span_sign (W z) (word z) (hd z) hs.le hh.le hr
    intro i
    let d := differenceAt W word s h i
    let a : ℕ → ℝ := fun n => L.val (d n)
    let y : Z → ℝ := fun x => diagonal (W x) (word x i) s h 0
    have pos (n : ℕ) : 0 ≤ a n := by
      have m := L.mono (fun x => (0:ℝ) * d n x) (d n)
        (continuous_const.mul (ct i n)) (ct i n)
        (fun x => by change 0 * d n x ≤ d n x; rw [zero_mul]; exact (differences (W x) (word x i) hs.le hh.le).1 n)
      rw [L.scale _ _ le_rfl (ct i n),zero_mul] at m
      exact m
    have tail (j : ℕ) (ε : ℝ) (he : 0 < ε) : ∃ k ≥ j, a (k+1) < ε := by
      obtain ⟨n,hn⟩ := exists_nat_gt (L.val y / ε)
      let k := j+n
      refine ⟨k,by unfold k; omega,?_⟩
      let b : ℝ := ((k+1:ℕ):ℝ)+1
      have upper : b*a (k+1) ≤ L.val y := by
        unfold a
        rw [← L.scale b _ (by unfold b; positivity) (ct i (k+1))]
        exact L.mono _ _ (continuous_const.mul (ct i (k+1))) (ct0 i)
          (fun x => divided (W x) (word x i) hs.le hh.le _)
      have lt : (n:ℝ) < b := by unfold b k; push_cast; linarith
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ b by unfold b; positivity)
      exact upper.trans_lt ((div_lt_iff₀ he).mp (hn.trans lt))
    have second : ∀ j, Dec a (j+1) ≤ r * Dec a j := matched levels hr (fit i)
    have step (j : ℕ) : a (j+1) ≤ r * a j := by
      by_contra! bad
      obtain ⟨k,hk,small⟩ := tail j _ (sub_pos.mpr bad)
      have forward (n : ℕ) (h : j ≤ n) :
          a (j+1)-r*a j ≤ a (n+1)-r*a n := by
        induction n, h using Nat.le_induction with
        | base => exact le_rfl
        | succ n _ ih =>
          have v := second n
          unfold Dec at v
          linarith only [ih,v]
      linarith only [small,forward k hk,mul_nonneg hr.le (pos k)]
    have localbound (j n : ℕ) : a (j+n) ≤ r^n*a j := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← Nat.add_assoc,pow_succ',mul_assoc]
        exact (step _).trans (mul_le_mul_of_nonneg_left ih hr.le)
    have current (j : ℕ) : d (j+1) z ≤ r*d j z := by
      have shift (x : Z) : LogConvex (fun n => d (j+n) x) := by
        have cv : LogConvex (fun n => d n x) :=
          differences (W x) (word x i) hs.le hh.le
        refine ⟨fun n => cv.1 _,fun n => ?_⟩
        simpa only [Nat.add_assoc] using cv.2 (j+n)
      exact phase_bound L (fun n => d (j+n)) (fun n => ct i _)
        shift hr (localbound j) z
    refine ⟨d 0 z,fun n => ?_⟩
    change d n z ≤ _
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (current n).trans (mul_le_mul_of_nonneg_left ih hr.le)
  exact ⟨sign,(resolvent_test (W z) (H z) Set.univ s h r dense_univ
      hs hh hr hr1 (law z)).mp sign⟩

end Challenge
#print axioms Challenge.one_level
