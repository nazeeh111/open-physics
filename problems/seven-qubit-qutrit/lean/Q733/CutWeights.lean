import Q733.Bound
import Q733.Support

/-! Pauli mass identities for the purity sums on balanced cuts.
All Pauli masses here use the unnormalized projector. Only the last
two strict estimates take the scalar bounds from moment certificates. -/
namespace Q733.Binary
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
attribute [local irreducible] doubles symbols

variable {k : ℕ} {V : Frame k}

def shell (V : Frame k) (j : ℕ) : ℝ :=
  ∑ p, if wt p = j then alpha V p else 0

lemma shell_pos (V : Frame k) (j : ℕ) : 0 ≤ shell V j := by
  apply sum_nonneg
  intro p _
  split
  · exact Complex.normSq_nonneg _
  · exact le_rfl

lemma shell_zero (h : Vᴴ * V = 1) : shell V 0 = (k:ℝ)*k := by
  simp [shell,wt_zero,alpha_zero h]

lemma sh_one : (univ.filter fun p : Label => wt p = 1) = symbols := by
  ext p
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨i,a,rfl⟩ := weight1_form h
    rw [symbols]
    exact mem_image.mpr ⟨(i,a),mem_univ _,rfl⟩
  · exact symbols_wt

lemma sh_two : (univ.filter fun p : Label => wt p = 2) = doubles := by
  ext p
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨i,a,j,b,hij,rfl⟩ := weight2_form h
    rw [doubles,ordered]
    rcases lt_or_gt_of_ne hij with hi|hi
    · exact mem_image.mpr ⟨((i,j),(a,b)),mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    · rw [add_comm]
      exact mem_image.mpr ⟨((j,i),(b,a)),mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  · exact doubles_wt

lemma shell_first (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p) :
    shell V 1 = (k:ℝ)*mean V (singles (proj V)) := by
  rw [shell,← sum_filter,sh_one,beta_single,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hw := symbols_wt hp
  exact scalar_mass (h p (by omega) (by omega))

lemma shell_second (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p) :
    shell V 2 = (k:ℝ)*mean V (pairs (proj V)) := by
  rw [shell,← sum_filter,sh_two,beta_pair,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hw := doubles_wt hp
  exact scalar_mass (h p (by omega) (by omega))

lemma mass_shell (V : Frame k) :
    massAll V = 3*shell V 0 + 3*shell V 1 + shell V 2 + shell V 3 := by
  simp only [massAll,shell,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have ht := bound p
  rw [coeffWeight]
  generalize wt p = n at *
  interval_cases n <;> norm_num

/-- The exact simplex identity on a three-column encoding with
all low-weight tests. No split-weight assumptions are needed. -/
theorem physical_simplex {V : Frame 3} (hv : Vᴴ * V = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p) :
    5*shell V 1 + shell V 2 + 3*shell V 3 +
      12*(mean V (spinMap (proj V)) + mean V (singles (spinMap (proj V)))) = 9 := by
  have hb := expanded_balance V
  rw [mass_shell, shell_zero hv, mean_proj hv, mean_add] at hb
  have h₁ := shell_first h
  have h₂ := shell_second h
  norm_num at hb h₁ h₂
  linarith only [hb,h₁,h₂]

/-- The rank-one Pauli identity with the nonnegative shadow removed. -/
theorem word_triplet {V : Frame 1} (hv : Vᴴ * V = 1) :
    shell V 3 ≤ 7 + shell V 1 + shell V 2 := by
  have h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p := by
    intro p _ _
    refine ⟨cut V (W p) 0 0, ?_⟩
    ext i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    simp
  have hb := mass_upper hv
  rw [mass_shell, shell_zero hv, ← beta_single, ← beta_pair] at hb
  have h₁ := shell_first h
  have h₂ := shell_second h
  norm_num at hb h₁ h₂
  linarith only [hb,h₁,h₂]

def fourthOperator : Op →ₗ[ℂ] Op :=
  (44:ℂ) • LinearMap.id + (16:ℂ) • singles +
  (2:ℂ) • ((2:ℂ) • pairs) + (16:ℂ) • spinMap

def fourthWeight (p : Label) : ℕ :=
  if wt p=0 then 9 else if wt p=1 then 6 else if wt p=2 then 4
  else if wt p=3 then 2 else if wt p=4 then 1 else 0

lemma fourth_eigen (p : Label) : fourthOperator (W p) =
    ((128:ℂ) * (fourthWeight p:ℂ)) • W p := by
  have hspin : spinMap (W p) = (-1:ℂ)^wt p • W p := reflect_W p
  simp only [fourthOperator,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.id_apply,pairs_W,hspin,singles_W]
  simp only [smul_smul,← add_smul]
  congr 1
  rw [aggregate_eval,fourthWeight]
  have ht := bound p
  generalize wt p = n at *
  interval_cases n <;> norm_num

lemma fourth_expansion (X : Op) :
    fourthOperator X = ∑ p, ((fourthWeight p:ℂ)*coeff X p) • W p := by
  apply smul_right_injective _ (by norm_num : (128:ℂ)≠0)
  change (128:ℂ) • fourthOperator X =
    (128:ℂ) • (∑ p, ((fourthWeight p:ℂ)*coeff X p) • W p)
  rw [← map_smul, ← inverse X, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul,fourth_eigen,smul_smul,smul_smul]
  have h (u v : ℂ) : v * (128 * u) = 128 * (u * v) := by ring
  rw [h]

lemma fourth_mass (V : Frame k) :
    mean V (fourthOperator (proj V)) =
    9*shell V 0 + 6*shell V 1 + 4*shell V 2 + 2*shell V 3 + shell V 4 := by
  rw [fourth_expansion,mean_sum]
  simp only [shell,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [mean_weighted V p (fourthWeight p),fourthWeight]
  have ht := bound p
  generalize wt p = n at *
  interval_cases n <;> norm_num

theorem physical_fourth {V : Frame 3} (hv : Vᴴ * V = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p) :
    3*shell V 4 + 2*shell V 1 + 8*shell V 2 + 6*shell V 3 =
      153 + 48*mean V (spinMap (proj V)) := by
  have hs (n : ℕ) (X : Op) : mean V ((n:ℂ) • X) = (n:ℝ)*mean V X :=
    mean_smul V n X
  have h44 (X : Op) : mean V ((44:ℂ) • X) = 44*mean V X := by
    simpa only [Nat.cast_ofNat] using hs 44 X
  have h16 (X : Op) : mean V ((16:ℂ) • X) = 16*mean V X := by
    simpa only [Nat.cast_ofNat] using hs 16 X
  have h2 (X : Op) : mean V ((2:ℂ) • X) = 2*mean V X := by
    simpa only [Nat.cast_ofNat] using hs 2 X
  have hb := fourth_mass V
  simp only [fourthOperator,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.id_apply,mean_add,h44,h16,h2,mean_proj hv,shell_zero hv] at hb
  have h₁ := shell_first h
  have h₂ := shell_second h
  norm_num at hb h₁ h₂
  linarith only [hb,h₁,h₂]

/-- The four-site count of squared expectations before division
by the square of the code dimension. -/
def fourSum (V : Frame 3) : ℝ :=
  20*shell V 1 + 10*shell V 2 + 4*shell V 3 + shell V 4

theorem four_estimate {V : Frame 3} (hv : Vᴴ * V = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p) :
    fourSum V / 9 ≤ 7 + 3*((4*shell V 1 + 2*shell V 2)/9) + 2/3*(shell V 1/9) := by
  unfold fourSum
  linarith only [physical_simplex hv h,physical_fourth hv h,
    shell_pos V 3,mean_shadow_pos V]

theorem four_threshold {V : Frame 3} (hv : Vᴴ * V = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p)
    (ha : shell V 1 / 9 < 135405/1000000)
    (hm : (4*shell V 1 + 2*shell V 2) / 9 < 1411/1000) :
    fourSum V / 9 < 34/3 := by
  linarith only [four_estimate hv h, ha, hm]

theorem four_pure {V : Frame 3} (hv : Vᴴ * V = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p)
    (ha : shell V 1 = 0) (hb : shell V 2 = 0)
    (hs : mean V (spinMap (proj V)) = 0) :
    fourSum V / 9 ≤ 19/3 := by
  unfold fourSum
  linarith only [physical_simplex hv h,physical_fourth hv h,mean_shadow_pos V,ha,hb,hs]

/-- Column isometries express arbitrary logical input vectors.
These have the same low-weight expectation values as the code. -/
lemma selected_mass {V : Frame 3} {J : Matrix (Fin 3) (Fin 1) ℂ}
    (hj : Jᴴ * J = 1) {p : Label} (h : detected V p) :
    9*alpha (V * J) p = alpha V p := by
  obtain ⟨z,hz⟩ := h
  have hh : cut (V * J) (W p) = Jᴴ * cut V (W p) * J := by
    simp only [cut,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  unfold alpha
  rw [hh,hz,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hj]
  simp only [trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,
    Complex.normSq_mul,Complex.normSq_natCast]
  norm_num
  ring

lemma selected_shell {V : Frame 3} {J : Matrix (Fin 3) (Fin 1) ℂ}
    (hj : Jᴴ * J = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p)
    (j : ℕ) (hl : 1 ≤ j) (hu : j ≤ 2) :
    9*shell (V * J) j = shell V j := by
  rw [shell,shell,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases e : wt p = j
  · rw [if_pos e,if_pos e]
    exact selected_mass hj (h p (e.symm ▸ hl) (e.symm ▸ hu))
  rw [if_neg e,if_neg e,mul_zero]

def wordSum (X : Frame 1) : ℝ := 15*shell X 1 + 5*shell X 2 + shell X 3

theorem word_estimate {V : Frame 3} {J : Matrix (Fin 3) (Fin 1) ℂ}
    (hv : Vᴴ * V = 1) (hj : Jᴴ * J = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p) :
    wordSum (V * J) ≤ 7 + (16*shell V 1 + 6*shell V 2)/9 := by
  have he : (V * J)ᴴ * (V * J) = 1 := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,
      hv,Matrix.one_mul,hj]
  unfold wordSum
  linarith only [word_triplet he,selected_shell hj h 1 le_rfl (by decide),
    selected_shell hj h 2 (by decide) le_rfl]

theorem word_threshold {V : Frame 3} {J : Matrix (Fin 3) (Fin 1) ℂ}
    (hv : Vᴴ * V = 1) (hj : Jᴴ * J = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p)
    (hm : (4*shell V 1 + 2*shell V 2)/9 < 1411/1000) :
    wordSum (V * J) < 35/3 := by
  linarith only [word_estimate hv hj h,hm,physical_simplex hv h,
    shell_pos V 3,mean_shadow_pos V,shadow_id V]

theorem pure_word_estimate {V : Frame 3} {J : Matrix (Fin 3) (Fin 1) ℂ}
    (hv : Vᴴ * V = 1) (hj : Jᴴ * J = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p)
    (ha : shell V 1 = 0) (hb : shell V 2 = 0) :
    wordSum (V * J) ≤ 7 := by
  linarith only [word_estimate hv hj h,ha,hb]


end
end Q733.Binary
