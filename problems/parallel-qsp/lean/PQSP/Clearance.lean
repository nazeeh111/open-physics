import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import PQSP.Cross

/-! A separated-list estimate from residues. -/
noncomputable section
namespace PQSP.Clearance
open Metric Finset PQSP.Exchange

/-- A half-radius inequality for a real part, proved by a disk map. -/
theorem half_harnack {c w : ℂ} {r a : ℝ} {F : ℂ → ℂ}
    (hr : 0 < r) (hw : dist w c = r)
    (hd : DifferentiableOn ℂ F (ball c (2*r))) (h₀ : F c = 0)
    (hb : ∀ z ∈ ball c (2*r), (F z).re ≤ a) : 3 * (F w).re ≤ 2*a := by
  have hc : c ∈ ball c (2*r) := mem_ball_self (by positivity)
  have ha : 0 ≤ a := by simpa [h₀] using hb c hc
  by_contra! h
  let b := (2*a+3*(F w).re)/4
  have hab : a < b := by dsimp [b]; linarith
  have hbp := ha.trans_lt hab
  let D := fun z => (2:ℂ)*b-F z
  have hs (z : ℂ) : ‖D z‖^2 = ‖F z‖^2 + 4*b*(b-(F z).re) := by
    simp only [D, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hlt (z : ℂ) (hz : z ∈ ball c (2*r)) : ‖F z‖ < ‖D z‖ := by
    have hh := mul_pos (show 0 < 4*b by positivity) (sub_pos.mpr ((hb z hz).trans_lt hab))
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [hs]; linarith)
  have hne (z : ℂ) (hz : z ∈ ball c (2*r)) : D z ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (hlt z hz))
  let g := fun z => F z / D z
  have hg : DifferentiableOn ℂ g (ball c (2*r)) :=
    hd.div ((differentiableOn_const _).sub hd) hne
  have hgc : g c = 0 := by simp [g,h₀]
  have hm : Set.MapsTo g (ball c (2*r)) (ball (g c) 1) := by
    intro z hz
    rw [mem_ball,hgc,dist_zero_right]
    dsimp only [g]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hne _ hz))]
    exact hlt z hz
  have hw' : w ∈ ball c (2*r) := mem_ball.mpr (by linarith)
  have ht := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hm hw'
  rw [hw,hgc,dist_zero_right, show 1/(2*r)*r=1/2 by field_simp; ring] at ht
  dsimp only [g] at ht
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hne _ hw'))] at ht
  have he : 4*‖F w‖^2 ≤ ‖D w‖^2 := by nlinarith [norm_nonneg (F w),norm_nonneg (D w)]
  rw [hs] at he
  have hp : 2*b < 3*(F w).re := by dsimp [b]; linarith
  have hx : 0 < (F w).re := by linarith
  have hl := mul_pos (sub_pos.mpr hp) (show 0 < (F w).re+2*b by positivity)
  nlinarith [Complex.re_le_norm (F w)]

variable {ι : Type*} {z : ι → ℂ} {A B : Finset ι} {c w : ℂ} {r : ℝ}

def away (z : ι → ℂ) (A : Finset ι) (c : ℂ) (r : ℝ) : Prop :=
  ∀ i ∈ A, r ≤ ‖c-z i‖

lemma positive (hr : 0 < r) (ha : away z A c r) : 0 < row z A c :=
  prod_pos fun i hi => hr.trans_le (ha i hi)

def logs (z : ι → ℂ) (A : Finset ι) (c w : ℂ) : ℂ :=
  ∑ i ∈ A, Complex.log ((w-z i)/(c-z i))

lemma within (ha : away z A c (4*r)) (hw : w ∈ closedBall c (2*r)) :
    away z A w (2*r) := by
  intro i hi
  have h0 := ha i hi
  rw [mem_closedBall,dist_eq_norm] at hw
  have ht' := norm_add_le (c-w) (w-z i)
  rw [sub_add_sub_cancel,norm_sub_rev c w] at ht'
  linarith

lemma logs_info (hr : 0 < r) (ha : away z A c (4*r)) :
    DifferentiableOn ℂ (logs z A c) (ball c (2*r)) ∧ logs z A c c = 0 ∧
    ∀ w ∈ ball c (2*r), (logs z A c w).re = Real.log (row z A w)-Real.log (row z A c) := by
  have h (i : ι) (hi : i ∈ A) : 0 < ‖c-z i‖ := lt_of_lt_of_le (by positivity) (ha i hi)
  refine ⟨?_,?_,?_⟩
  · apply DifferentiableOn.sum
    intro i hi
    apply DifferentiableOn.clog
    · fun_prop
    intro w hw
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have hu : ‖(w-c)/(c-z i)‖ < 1 := by
      rw [norm_div, div_lt_one (h i hi)]
      rw [mem_ball,dist_eq_norm] at hw
      linarith [ha i hi]
    have he : (w-z i)/(c-z i) = 1 + (w-c)/(c-z i) := by
      field_simp [norm_pos_iff.mp (h i hi)]
    rw [he, Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp (Complex.abs_re_le_norm ((w-c)/(c-z i)))).1]
  · exact sum_eq_zero fun i hi => by rw [div_self (norm_pos_iff.mp (h i hi)),Complex.log_one]
  · intro w hw
    have hu := within ha (ball_subset_closedBall hw)
    have ht (i : ι) (hi : i ∈ A) : 0 < ‖w-z i‖ := lt_of_lt_of_le (by positivity) (hu i hi)
    unfold logs row
    rw [Complex.re_sum,Real.log_prod _ _ (fun i hi => (ht i hi).ne'),
      Real.log_prod _ _ (fun i hi => (h i hi).ne'),←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [Complex.log_re,norm_div,Real.log_div (ht i hi).ne' (h i hi).ne']

def quotient (z : ι → ℂ) (A B : Finset ι) (w : ℂ) : ℂ :=
  (∏ i ∈ A, (w-z i))/(∏ i ∈ B, (w-z i))

lemma quotient_norm : ‖quotient z A B w‖ = row z A w / row z B w := by
  simp only [quotient, row, norm_div, norm_prod]

lemma quotient_diff (hr : 0 < r) (hb : away z B c (4*r)) :
    DifferentiableOn ℂ (quotient z A B) (closedBall c (2*r)) := by
  apply DifferentiableOn.div
  · fun_prop
  · fun_prop
  intro w hw
  refine prod_ne_zero_iff.mpr fun i hi => norm_pos_iff.mp ?_
  exact lt_of_lt_of_le (by positivity) (within hb hw i hi)

/-- On the circle at half radius a regular quotient reaching at least
half of its disk bound is controlled by its central value. -/
theorem local_peak (hr : 0 < r) (ha : away z A c (4*r)) (hb : away z B c (4*r))
    (hw : dist w c = r)
    (hm : ∀ v ∈ sphere c (2*r), ‖quotient z A B v‖ ≤ 2*‖quotient z A B w‖) :
    ‖quotient z A B w‖ ≤ 4*‖quotient z A B c‖ := by
  obtain ⟨da,za,ea⟩ := logs_info hr ha
  obtain ⟨db,zb,eb⟩ := logs_info hr hb
  have hv : w ∈ ball c (2*r) := mem_ball.mpr (by linarith)
  have hc : c ∈ ball c (2*r) := mem_ball_self (by positivity)
  have hp (v) (h : v ∈ ball c (2*r)) : 0 < ‖quotient z A B v‖ := by
    rw [quotient_norm]
    exact div_pos (positive (by positivity) (within ha (ball_subset_closedBall h)))
      (positive (by positivity) (within hb (ball_subset_closedBall h)))
  have he (v) (h : v ∈ ball c (2*r)) :
      (logs z A c v-logs z B c v).re =
      Real.log ‖quotient z A B v‖ - Real.log ‖quotient z A B c‖ := by
    have h₁ := positive (show 0 < 4*r by positivity) ha
    have h₂ := positive (show 0 < 4*r by positivity) hb
    have h₃ := positive (show 0 < 2*r by positivity) (within ha (ball_subset_closedBall h))
    have h₄ := positive (show 0 < 2*r by positivity) (within hb (ball_subset_closedBall h))
    rw [Complex.sub_re,ea v h,eb v h,quotient_norm,quotient_norm,
      Real.log_div h₃.ne' h₄.ne', Real.log_div h₁.ne' h₂.ne']
    ring
  have hq : DiffContOnCl ℂ (quotient z A B) (closedBall c (2*r)) :=
    DifferentiableOn.diffContOnCl (by rw [isClosed_closedBall.closure_eq]; exact quotient_diff hr hb)
  have hln (v) (hv : v ∈ ball c (2*r)) :
      (logs z A c v-logs z B c v).re ≤
      Real.log (2*‖quotient z A B w‖) - Real.log ‖quotient z A B c‖ := by
    rw [he v hv]
    refine sub_le_sub ?_ le_rfl
    apply Real.log_le_log (hp _ hv)
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hq
    · rwa [frontier_closedBall _ (by positivity)]
    · exact subset_closure (ball_subset_closedBall hv)
  have hh := half_harnack hr hw (da.sub db) (by simp [za,zb]) hln
  change 3 * (logs z A c w - logs z B c w).re ≤ _ at hh
  rw [he w hv,Real.log_mul (by norm_num) (hp _ hv).ne'] at hh
  apply (Real.log_le_log_iff (hp _ hv) (mul_pos (by norm_num) (hp _ hc))).mp
  rw [Real.log_mul (by norm_num) (hp _ hc).ne',show (4:ℝ)=2*2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  linarith

/- Inversion about one pole lets the maximum principle include infinity. -/
def lin (z : ι → ℂ) (p u : ℂ) (i : ι) := 1 + (p - z i) * u
def exterior (z : ι → ℂ) (B : Finset ι) (p : ℂ) (r : ℝ) : Set ℂ :=
  {u | ∀ i ∈ B, r*‖u‖ ≤ ‖lin z p u i‖}
def invQ (z : ι → ℂ) (A B : Finset ι) (p u : ℂ) :=
  (∏ i ∈ A, lin z p u i)/(∏ i ∈ B, lin z p u i)

variable {p u : ℂ}
lemma lin_eq (p : ℂ) (hu : u ≠ 0) (i : ι) :
    lin z p u i = (p + u⁻¹ - z i)*u := by
  unfold lin
  field_simp
  ring

lemma invQ_eq (h : A.card = B.card) (hu : u ≠ 0) :
    invQ z A B p u = quotient z A B (p+u⁻¹) := by
  simp only [invQ,lin_eq p hu,prod_mul_distrib,prod_const,h,quotient]
  exact mul_div_mul_right _ _ (pow_ne_zero _ hu)

lemma closed_exterior : IsClosed (exterior z B p r) := by
  simp only [exterior, Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by unfold lin; fun_prop)

lemma ext_diff (hr : 0 < r) : DifferentiableOn ℂ (invQ z A B p) (exterior z B p r) := by
  apply DifferentiableOn.div
  · unfold lin; fun_prop
  · unfold lin; fun_prop
  intro u hu
  apply prod_ne_zero_iff.mpr
  intro i hi
  by_cases u0 : u = 0
  · simp [u0,lin]
  · exact norm_pos_iff.mp ((mul_pos hr (norm_pos_iff.mpr u0)).trans_le (hu i hi))

lemma ext_iff (hu : u ≠ 0) :
    u ∈ exterior z B p r ↔ away z B (p+u⁻¹) r := by
  unfold exterior away
  simp only [Set.mem_setOf_eq,lin_eq p hu,norm_mul]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    ⟨fun h => le_of_mul_le_mul_right h (norm_pos_iff.mpr hu),
     fun h => mul_le_mul_of_nonneg_right h (norm_nonneg _)⟩

lemma front_eq (hf : u ∈ frontier (exterior z B p r)) :
    ∃ i ∈ B, ‖lin z p u i‖ = r*‖u‖ := by
  have hu : u ∈ exterior z B p r := closed_exterior.closure_eq ▸
    (frontier_subset_closure hf : u ∈ closure (exterior z B p r))
  by_contra! hn
  apply hf.2
  rw [mem_interior_iff_mem_nhds]
  change ∀ᶠ v in nhds u, ∀ i ∈ B, r*‖v‖ ≤ ‖lin z p v i‖
  apply (B.eventually_all).mpr
  intro i hi
  have ha : ContinuousAt (fun v : ℂ => r*‖v‖) u := by fun_prop
  have hb : ContinuousAt (fun v : ℂ => ‖lin z p v i‖) u := by unfold lin; fun_prop
  exact (ha.eventually_lt hb (lt_of_le_of_ne (hu i hi) (Ne.symm (hn i hi)))).mono
    fun _ h => le_of_lt h

lemma attain (hr : 0 < r) (h : A.card = B.card) (hb : B.Nonempty) :
    ∃ i ∈ B, ∃ w : ℂ, dist w (z i) = r ∧ away z B w r ∧
    ∀ v : ℂ, away z B v r → ‖quotient z A B v‖ ≤ ‖quotient z A B w‖ := by
  obtain ⟨j,hj⟩ := hb
  have hbd : Bornology.IsBounded (exterior z B (z j) r) := by
    apply (isBounded_closedBall (x := (0:ℂ)) (r := 1/r)).subset
    intro u hu
    rw [mem_closedBall,dist_zero_right,le_div_iff₀ hr,mul_comm]
    simpa [lin] using hu j hj
  have hne : (exterior z B (z j) r).Nonempty := ⟨0,by simp [exterior,lin]⟩
  have hd : DiffContOnCl ℂ (invQ z A B (z j)) (exterior z B (z j) r) :=
    DifferentiableOn.diffContOnCl (by rw [closed_exterior.closure_eq]; exact ext_diff hr)
  obtain ⟨u,hf,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm hbd hne hd
  obtain ⟨i,hi,he⟩ := front_eq hf
  have hu : u ≠ 0 := by rintro rfl; simp [lin] at he
  rw [lin_eq _ hu, norm_mul] at he
  have hw : u ∈ exterior z B (z j) r := by
    rw [← closed_exterior.closure_eq]
    exact frontier_subset_closure hf
  refine ⟨i,hi,z j+u⁻¹,?_,(ext_iff hu).mp hw,?_⟩
  · rw [dist_eq_norm]
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hu) he
  intro v hv
  have hv0 : v-z j ≠ 0 := norm_pos_iff.mp (hr.trans_le (hv j hj))
  have heq : z j+((v-z j)⁻¹)⁻¹ = v := by rw [inv_inv]; abel
  have hv' : (v-z j)⁻¹ ∈ exterior z B (z j) r := (ext_iff (inv_ne_zero hv0)).mpr
    (by rwa [heq])
  have ht : ‖invQ z A B (z j) (v-z j)⁻¹‖ ≤ ‖invQ z A B (z j) u‖ :=
    hm (subset_closure hv')
  rwa [invQ_eq h (inv_ne_zero hv0),invQ_eq h hu,heq] at ht

variable [DecidableEq ι]

lemma remove (z : ι → ℂ) (A B : Finset ι) {i : ι} (hi : i ∈ B)
    {v : ℂ} (hv : v - z i ≠ 0) :
    ‖quotient z A (B.erase i) v‖ = ‖v-z i‖ * ‖quotient z A B v‖ := by
  rw [quotient_norm,quotient_norm]
  have h : row z B v = ‖v-z i‖ * row z (B.erase i) v :=
    (mul_prod_erase B (fun j => ‖v-z j‖) hi).symm
  rw [h,div_mul_eq_div_div_swap, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hv)]

/-- The maximal modulus on the exterior of the pole disks is attained
on a boundary circle. Its value is at most four times the modulus of
the corresponding residue divided by the disk radius. -/
theorem pole_control (hr : 0 < r) (hsep : ∀ i j, i ≠ j → 4*r ≤ ‖z i-z j‖)
    (h : A.card = B.card) (hd : Disjoint A B) (hb : B.Nonempty) :
    ∃ i ∈ B, ∀ v : ℂ, away z B v r → r*‖quotient z A B v‖ ≤ 4*‖res z B A i‖ := by
  obtain ⟨i,hi,w,hw,hwa,hm⟩ := attain hr h hb
  have ha : away z A (z i) (4*r) := by
    intro j hj
    exact hsep i j (fun e => disjoint_left.mp hd hj (e ▸ hi))
  have hb' : away z (B.erase i) (z i) (4*r) := by
    intro j hj
    exact hsep i j (mem_erase.mp hj).1.symm
  have h1 : ‖w-z i‖ = r := by rwa [dist_eq_norm] at hw
  have hred := remove z A B hi (v := w) (norm_pos_iff.mp (by rw [h1]; exact hr))
  rw [h1] at hred
  have hpk : ∀ v ∈ sphere (z i) (2*r),
      ‖quotient z A (B.erase i) v‖ ≤ 2*‖quotient z A (B.erase i) w‖ := by
    intro v hv
    have hvd : ‖v-z i‖ = 2*r := by rwa [mem_sphere,dist_eq_norm] at hv
    have hvb := within hb' (sphere_subset_closedBall hv)
    have hv' : away z B v r := by
      intro j hj
      by_cases hi' : j = i
      · rw [hi',hvd]; linarith
      · linarith [hvb j (mem_erase.mpr ⟨hi',hj⟩)]
    have hv0 : v-z i ≠ 0 := norm_pos_iff.mp (hr.trans_le (hv' i hi))
    rw [remove z A B hi hv0,hvd,hred, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm v hv') hr.le)
      (by norm_num)
  have hs := local_peak hr ha hb' hw hpk
  have he : ‖quotient z A (B.erase i) (z i)‖ = ‖res z B A i‖ := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < A.card by rw [h]; exact card_pos.mpr hb)
    rw [quotient_norm,norm_res hj]
    exact congrArg (fun x => x / row z (B.erase i) (z i))
      (mul_prod_erase A (fun j => ‖z i-z j‖) hj).symm
  rw [he,hred] at hs
  exact ⟨i,hi,fun v hv => (mul_le_mul_of_nonneg_left (hm v hv) hr.le).trans hs⟩

/-- A simultaneous two-point estimate for every separated, even list.
It does not require either point to be a maximizer. -/
theorem separated [Fintype ι] {m : ℕ} {L : ℝ} (hr : 0 < r)
    (hn : Fintype.card ι = 2*m) (hm : 0 < m)
    (hsep : ∀ i j, i ≠ j → 4*r ≤ ‖z i-z j‖)
    (hb : ∀ i j, ‖z i-z j‖ ≤ L) :
    ∃ A : Finset ι, A.card = m ∧ Aᶜ.card = m ∧
      ∀ x y : ℂ, away z Finset.univ x r → away z Finset.univ y r →
      r^2 * (row z A x * row z Aᶜ y) ≤ (4*L)^2 * (row z Aᶜ x * row z A y) := by
  have hz : Function.Injective z := by
    intro i j hij
    by_contra he
    have ht := hsep i j he
    rw [hij, sub_self, norm_zero] at ht
    linarith
  obtain ⟨A,ha,hx⟩ := exists_exchange hz m (by omega)
  have hc : Aᶜ.card = m := by rw [card_compl]; omega
  have hn₁ : A.Nonempty := card_pos.mp (by omega)
  have hn₂ : Aᶜ.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi,hu⟩ := pole_control hr hsep (hc.trans ha.symm) disjoint_compl_left hn₁
  obtain ⟨j,hj,hv⟩ := pole_control hr hsep (ha.trans hc.symm) disjoint_compl_right hn₂
  have hd : 0 < ‖z j-z i‖ := lt_of_lt_of_le (by positivity)
    (hsep j i (fun e => mem_compl.mp hj (e.symm ▸ hi)))
  have he := norm_swap hz disjoint_compl_right hi hj (hx i hi j hj)
  rw [norm_div,norm_pow,div_le_iff₀ (by positivity),one_mul,norm_mul] at he
  have hL : ‖res z A Aᶜ i‖*‖res z Aᶜ A j‖ ≤ L^2 :=
    he.trans (pow_le_pow_left₀ hd.le (hb j i) _)
  refine ⟨A,ha,hc,?_⟩
  intro x y hx' hy'
  have hx₀ : away z Aᶜ x r := fun t _ => hx' t (mem_univ t)
  have hy₀ : away z A y r := fun t _ => hy' t (mem_univ t)
  have ht := mul_le_mul (hv _ hx₀) (hu _ hy₀) (by positivity) (by positivity)
  rw [quotient_norm,quotient_norm,mul_mul_mul_comm,div_mul_div_comm,←sq,←mul_div_assoc,
      div_le_iff₀ (mul_pos (positive hr hx₀) (positive hr hy₀))] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ (mul_pos (positive hr hx₀) (positive hr hy₀)).le
  nlinarith


/-- Cost form for a separated list on an arbitrary test set. The
reference M bounds the *whole* product on that set. -/
theorem separated_cost [Fintype ι] {m : ℕ} {L M : ℝ} (X : Set ℂ)
    (hr : 0 < r) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hn : Fintype.card ι = 2*m) (hm : 0 < m)
    (hsep : ∀ i j, i ≠ j → 4*r ≤ ‖z i-z j‖)
    (hb : ∀ i j, ‖z i-z j‖ ≤ L)
    (hh : ∀ x ∈ X, ∀ i, r ≤ ‖x-z i‖)
    (hu : ∀ x ∈ X, row z univ x ≤ M) :
    ∃ A : Finset ι, A.card = m ∧ Aᶜ.card = m ∧
      ∀ x ∈ X, ∀ y ∈ X, r * (row z A x * row z Aᶜ y) ≤ 4*L*M := by
  obtain ⟨A,ha,hc,hp⟩ := separated hr hn hm hsep hb
  refine ⟨A,ha,hc,?_⟩
  intro x hx y hy
  have hn₁ : 0 < row z A x := positive hr (fun i _ => hh x hx i)
  have hn₂ : 0 < row z Aᶜ y := positive hr (fun i _ => hh y hy i)
  have hm₁ : 0 < row z univ y := positive hr (fun i _ => hh y hy i)
  have he (v : ℂ) : row z A v * row z Aᶜ v = row z univ v :=
    prod_mul_prod_compl A (fun i => ‖v-z i‖)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = r^2 * (row z A x * row z Aᶜ y) * (row z A x * row z Aᶜ y) := by ring
    _ ≤ (4*L)^2 * (row z Aᶜ x * row z A y) * (row z A x * row z Aᶜ y) :=
      mul_le_mul_of_nonneg_right (hp x y (fun i _ => hh x hx i) (fun i _ => hh y hy i))
        (mul_pos hn₁ hn₂).le
    _ = (4*L)^2 * (row z univ x * row z univ y) := by rw [← he x, ← he y]; ring
    _ ≤ (4*L)^2 * (M*M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hu x hx) (hu y hy) hm₁.le hM) (sq_nonneg _)
    _ = _ := by ring
end PQSP.Clearance
