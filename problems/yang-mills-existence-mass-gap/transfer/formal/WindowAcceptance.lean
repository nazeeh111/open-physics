import Window
import Acceptance

/-! From bounded windows to the physical sign. The dense set may
be the linear span of the tested words. -/
noncomputable section
open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap
open YangMills.Transfer YangMills.Ratios YangMills.Bridge
namespace YangMills.Window

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem diagonal_nonneg (W : Heat E) (v : E) {s h : ℝ} (hs : 0 ≤ s)
    (hh : 0 ≤ h) (n : ℕ) : 0 ≤ diagonal W v s h n := by
  let t := (s+(n:ℝ)*h)/2
  have ht : 0 ≤ t := by unfold t; positivity
  have a : ⟪W.S t v,W.S t v⟫_ℂ = ⟪v,W.S (s+n*h) v⟫_ℂ := by
    have symm : ∀ x y, ⟪W.S t x,y⟫_ℂ = ⟪x,W.S t y⟫_ℂ :=
      isSelfAdjoint_iff_isSymmetric.mp (W.self t ht)
    rw [symm,← ContinuousLinearMap.mul_apply,
       ← W.add t t ht ht,show t+t=s+n*h by unfold t; ring]
  have hn := sq_nonneg ‖W.S t v‖
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), a] at hn
  exact hn

theorem divided (W : Heat E) (v : E) {s h : ℝ} (hs : 0 ≤ s)
    (hh : 0 ≤ h) (n : ℕ) :
    ((n:ℝ)+1)*Dec (diagonal W v s h) n ≤ diagonal W v s h 0 := by
  let y := diagonal W v s h
  have pos : ∀ k, 0 ≤ y k := diagonal_nonneg W v hs hh
  have convex : LogConvex (Dec y) := differences W v hs hh
  have dec (k : ℕ) : y k ≤ y 0 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (sub_nonneg.mp (convex.1 k)).trans ih
  have step (k : ℕ) : Dec y (k+1) ≤ Dec y k := by
    let f := fun i => Dec y (k+i)
    have shape : LogConvex f := by
      constructor
      · exact fun i => convex.1 _
      · intro i
        simpa only [f,Nat.add_assoc] using convex.2 (k+i)
    have bound (i : ℕ) : f i ≤ (1:ℝ)^i*y 0 := by
      rw [one_pow, one_mul]
      exact (sub_le_self _ (pos _)).trans (dec _)
    have res := ratio_of_bound shape zero_lt_one bound
    simpa only [one_mul,f,Nat.add_zero] using res
  have acc (k : ℕ) : ((k:ℝ)+1)*Dec y k ≤ y 0 - y (k+1) := by
    induction k with
    | zero => simp [Dec]
    | succ k ih =>
      have h1 := mul_le_mul_of_nonneg_left (step k) (by positivity : 0 ≤ (k:ℝ)+1)
      rw [Nat.cast_succ]
      have h2 : Dec y (k+1) = y (k+1) - y (k+1+1) := rfl
      linarith only [h1,h2,ih]
  exact (acc n).trans (sub_le_self _ (pos _))

theorem span_sign {I : Type*} (W : Heat E) (word : I → E)
    (dense : Dense (Submodule.span ℂ (Set.range word) : Set E))
    {s h r : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hr : 0 < r)
    (bound : ∀ i, ∃ B : ℝ, ∀ n : ℕ, Dec (diagonal W (word i) s h) n ≤ r^n*B) :
    ThreeTime W Set.univ s h r := by
  apply YangMills.Bridge.sign W dense hs hh
  intro v hv
  let D : E → ℕ → ℝ := fun x => Dec (diagonal W x s h)
  have total : ∃ B : ℝ, ∀ n : ℕ, D v n ≤ r^n*B := by
    change v ∈ Submodule.span ℂ (Set.range word) at hv
    refine Submodule.span_induction
      (p := fun x _ => ∃ B : ℝ, ∀ n : ℕ, D x n ≤ r^n*B) ?_ ?_ ?_ ?_ hv
    · rintro x ⟨i,rfl⟩
      exact bound i
    · exact ⟨0,fun n => by simp [D,Dec,diagonal]⟩
    · intro x y _ _ hx hy
      obtain ⟨X,hX⟩ := hx
      obtain ⟨Y,hY⟩ := hy
      refine ⟨2*(X+Y),fun n => ?_⟩
      have para : D (x+y) n + D (x-y) n = 2*(D x n+D y n) := by
        simp only [D,Dec,diagonal,map_add,map_sub,inner_add_left,inner_sub_left,
          inner_add_right,inner_sub_right,Complex.add_re,Complex.sub_re]
        ring
      have nonneg : 0 ≤ D (x-y) n := (differences W _ hs hh).1 n
      linarith only [para,nonneg,hX n,hY n]
    · intro c x _ hx
      obtain ⟨X,hX⟩ := hx
      let f := c.re^2+c.im^2
      refine ⟨f*X,fun n => ?_⟩
      have same : D (c • x) n = f * D x n := by
        simp only [D,Dec,diagonal,map_smul,inner_smul_left,inner_smul_right,
          Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,f]
        ring
      rw [same,mul_left_comm (r^n) f X]
      exact mul_le_mul_of_nonneg_left (hX n) (by unfold f; positivity)
  obtain ⟨B,hB⟩ := total
  exact ratio_of_bound (differences W v hs hh) hr hB

end YangMills.Window

namespace Challenge
open YangMills.Window
variable {Z I : Type*} [TopologicalSpace Z] {V : Z → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℂ (V z)]
  [∀ z, CompleteSpace (V z)]

theorem growing_windows (L : Average Z) (W : ∀ z, Heat (V z))
    (H : ∀ z, Hamiltonian (V z)) (word : ∀ z, I → V z)
    (s h p r : ℝ) (hs : 0 < s) (hh : 0 < h)
    (hp : p < 1) (hr : 0 < r) (hr1 : r < 1) (hpr : (1-p)*r=p)
    (law : ∀ z, related (W z) (H z))
    (hd : ∀ z, Dense (Submodule.span ℂ (Set.range (word z)) : Set (V z)))
    (ct0 : ∀ i, Continuous (fun z => diagonal (W z) (word z i) s h 0))
    (ct : ∀ i n, Continuous (differenceAt W word s h i n))
    (win : ∀ i, Windows (fun j => L.val (differenceAt W word s h i j)) p r)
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
    have step := YangMills.Window.first hp hr hpr (win i) pos tail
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
#print axioms YangMills.Window.diagonal_nonneg
#print axioms YangMills.Window.divided
#print axioms YangMills.Window.span_sign
#print axioms Challenge.growing_windows
