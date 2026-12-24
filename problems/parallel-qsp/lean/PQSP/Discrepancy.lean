import PQSP.Smooth

/-! The truncated log potential changes in a bounded number of cells per level. -/
noncomputable section
open Finset
namespace PQSP
open scoped Classical

variable {ι : Type*} [Fintype ι] {w : ι → ℂ} {x : ι → ℝ} {L l : ℕ}
  {u v : Key} {z : ℂ}

def Near (w : ι → ℂ) (z : ℂ) (l : ℕ) (u : Key) : Prop :=
  ∃ i ∈ square w l u, ‖z-w i‖ < 2 * rad l

def remainder (w : ι → ℂ) (z : ℂ) (l : ℕ) (i : ι) : ℝ :=
  if Near w z l (grid w l i) then potential w z (Real.log (rad l)) i else 0

theorem parent_near (hv : v ∈ kids w l u) (h : Near w z (l+1) v) :
    Near w z l u := by
  obtain ⟨i, hi, he⟩ := h
  rw [rad_next] at he
  exact ⟨i, child_subset hv hi, by linarith [rad_pos l]⟩

theorem far_child (bal : Balanced w (grid w) (L+L) x) (hl : l < L)
    (hn : (Fintype.card ι : ℝ) ≤ 2^L) (hv : v ∈ kids w l u)
    (h : Near w z l u) (h' : ¬Near w z (l+1) v) :
    |Disc (square w (l+1) v) x (potential w z (Real.log (rad (l+1))))| ≤ 46 := by
  have sep : Separate w z (l+1) v (1/2) := by
    intro i hi
    have hh : 2*rad (l+1) ≤ ‖z-w i‖ := le_of_not_gt (fun e => h' ⟨i,hi,e⟩)
    linarith
  let a := Real.log (rad (l+1))
  obtain ⟨P, hP, hp⟩ := local_approx sep a (by norm_num) le_rfl
  have he := smooth_error bal z a L (by omega : l+1+L ≤ L+L)
    (by norm_num) le_rfl sep P hP hp
  have hfrac : 2*(Fintype.card ι : ℝ)/2^L ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he' : |Disc (square w (l+1) v) x (fun i => potential w z a i-P i)| ≤ 16 := by
    refine he.trans ?_
    linarith
  have hsmall : ∀ i ∈ square w (l+1) v, |P i| ≤ 6 := by
    intro i hi
    obtain ⟨j,hj,hd⟩ := h
    have hd' : ‖w j-w i‖ ≤ rad l :=
      key_close ((mem_cell.mp hj).trans (mem_cell.mp (child_subset hv hi)).symm)
    have hup : ‖z-w i‖ ≤ 6 * rad (l+1) := by
      rw [rad_next]
      linarith [norm_sub_le_norm_sub_add_norm_sub z (w j) (w i)]
    have hlow := sep i hi
    have hr := rad_pos (l+1)
    have hpos : 0 < ‖z-w i‖ := by linarith
    have lo : 1 ≤ ‖z-w i‖ / rad (l+1) := (le_div_iff₀ hr).mpr (by linarith)
    have up := (div_le_iff₀ hr).mpr hup
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < ‖z-w i‖ / rad (l+1))
    have hnonneg := Real.log_nonneg lo
    rw [Real.log_div hpos.ne' hr.ne'] at hlog hnonneg
    have herror := abs_le.mp (hp i hi)
    change -_ ≤ Real.log ‖z-w i‖ - Real.log (rad (l+1)) - P i ∧
      Real.log ‖z-w i‖ - Real.log (rad (l+1)) - P i ≤ _ at herror
    rw [abs_le]
    constructor <;> linarith [herror.1,herror.2]
  have hb := bal.2.2 (l+1) (by omega) v P hP 6 (by norm_num) hsmall
  exact (disc_split _ _ _ P).trans ((add_le_add he' hb).trans (by norm_num))

theorem step_charge (bal : Balanced w (grid w) (L+L) x) (hl : l < L)
    (hn : (Fintype.card ι : ℝ) ≤ 2^L) (h : Near w z l u) :
    |Disc (square w l u) x (fun i => remainder w z l i - remainder w z (l+1) i)| ≤ 189 := by
  have hc : |Real.log 2| ≤ 1 := by
    rw [abs_of_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  let g := fun i => potential w z (Real.log (rad (l+1))) i - remainder w z (l+1) i
  have hg : |Disc (square w l u) x g| ≤ 4*46 := by
    apply sum_four (by norm_num)
    intro v hv
    by_cases ht : Near w z (l+1) v
    · have e : ∀ i ∈ square w (l+1) v, g i = 0 := by
        intro i hi; simp [g, remainder, mem_cell.mp hi, ht]
      rw [disc_congr (g := fun _ => 0) e]
      simp [Disc]
    · have e : ∀ i ∈ square w (l+1) v, g i = potential w z (Real.log (rad (l+1))) i := by
        intro i hi; simp [g, remainder, mem_cell.mp hi, ht]
      rw [disc_congr e]
      exact far_child bal hl hn hv h ht
  have eq : ∀ i ∈ square w l u, remainder w z l i - remainder w z (l+1) i = g i - Real.log 2 := by
    intro i hi
    have hval : remainder w z l i = potential w z (Real.log (rad l)) i := by
      simp [remainder, mem_cell.mp hi, h]
    rw [hval]
    unfold g potential
    rw [rad_next, Real.log_div (rad_pos _).ne' (by norm_num)]
    ring
  have hh := bal.2.2 l (by omega) u _ (fits_const w (Real.log 2)) 1 (by norm_num)
    (fun _ _ => hc)
  rw [disc_congr eq, disc_sub]
  exact (abs_sub _ _).trans ((add_le_add hg hh).trans (by norm_num))


theorem near_grid_general (l : ℕ) (z : ℂ) (n : ℕ) (hn : 9 ≤ n) :
    ∃ S : Finset Key, S.card ≤ n*n ∧ ∀ w : ℂ, ‖z-w‖ ≤ 2*rad l → key l w ∈ S := by
  let b := fun u : ℤ => block (u-4) n
  have mono (u : ℤ) : block (u-4) 9 ⊆ b u := image_mono (fun i : ℕ => u-4+(i:ℤ)) (range_mono hn)
  refine ⟨b (ix l z.re) ×ˢ b (ix l z.im), ?_, ?_⟩
  · rw [card_product]
    exact Nat.mul_le_mul (block_card _ _) (block_card _ _)
  · intro w h
    have h₁ : |z.re-w.re| ≤ 2*rad l := (Complex.abs_re_le_norm (z-w)).trans h
    have h₂ : |z.im-w.im| ≤ 2*rad l := (Complex.abs_im_le_norm (z-w)).trans h
    rw [mem_product]
    exact ⟨mono _ (ix_near h₁),mono _ (ix_near h₂)⟩

theorem scale_charge (bal : Balanced w (grid w) (L+L) x) (hl : l < L)
    (hn : (Fintype.card ι : ℝ) ≤ 2^L) (z : ℂ) :
    |Disc univ x (fun i => remainder w z l i - remainder w z (l+1) i)| ≤ 15309 := by
  let cells := (univ.image (grid w l)).filter fun t => Near w z l t
  obtain ⟨S,hS,hin⟩ := near_grid_general l z 9 le_rfl
  have hsub : cells ⊆ S := by
    intro u hu
    have hnear : Near w z l u := (mem_filter.mp hu).2
    obtain ⟨i, hi, hh⟩ := hnear
    have e := mem_cell.mp hi
    exact e ▸ hin (w i) hh.le
  have hc : cells.card ≤ 81 := (card_le_card hsub).trans hS
  let f := fun i => remainder w z l i - remainder w z (l+1) i
  have hd : Disc univ x f = ∑ t ∈ cells, Disc (square w l t) x f := by
    have hi : ∀ i ∈ (univ : Finset ι), grid w l i ∈ univ.image (grid w l) :=
      fun i h => mem_image_of_mem _ h
    unfold Disc
    rw [← sum_fiberwise_of_maps_to hi]
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro t ht notin
    have h : ¬Near w z l t := fun hn => notin (mem_filter.mpr ⟨ht,hn⟩)
    apply sum_eq_zero
    intro i hi'
    have hchild : ¬Near w z (l+1) (grid w (l+1) i) := fun hn =>
      h (parent_near (mem_image_of_mem _ hi') hn)
    have he : grid w l i = t := mem_cell.mp hi'
    simp [f,remainder,he,h,hchild]
  change |Disc univ x f| ≤ _
  rw [hd]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h' : ∀ t ∈ cells, |Disc (square w l t) x f| ≤ 189 := by
    intro t ht; exact step_charge bal hl hn (mem_filter.mp ht).2
  refine (sum_le_sum h').trans ?_
  rw [sum_const, nsmul_eq_mul]
  have : (cells.card : ℝ) ≤ 81 := by exact_mod_cast hc
  linarith

theorem potential_bound (bal : Balanced w (grid w) (L+L) x)
    (hn : (Fintype.card ι : ℝ) ≤ 2^L) (z : ℂ)
    (hi : ∀ i, ‖z-w i‖ < 4) (lo : ∀ i, 2*rad L ≤ ‖z-w i‖) :
    |∑ i, x i * Real.log ‖z-w i‖| ≤ 15309*(L:ℝ) := by
  let f := fun l => Disc univ x (remainder w z l)
  have start : f 0 = ∑ i, x i * Real.log ‖z-w i‖ := by
    have he : remainder w z 0 = potential w z (Real.log (rad 0)) := by
      funext i
      exact if_pos (show Near w z 0 (grid w 0 i) from
        ⟨i,mem_cell.mpr rfl, by norm_num [rad]; exact hi i⟩)
    simp only [f, he, Disc, potential, mul_sub, sum_sub_distrib, ← sum_mul,
      bal.2.1, zero_mul, sub_zero]
  have stop : f L = 0 := by
    have hh : ∀ t, ¬ Near w z L t := by
      rintro t ⟨i,_,h⟩; exact (not_lt.mpr (lo i)) h
    simp [f, Disc, remainder, hh]
  have accum : ∀ l ≤ L, |f 0-f l| ≤ 15309*(l:ℝ) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro hl
      have h := scale_charge bal hl hn z
      rw [disc_sub] at h
      have e : |f l - f (l+1)| ≤ 15309 := h
      refine (abs_sub_le (f 0) (f l) _).trans ?_
      push_cast
      linarith [ih (by omega)]
  simpa [start, stop] using accum L le_rfl

end PQSP
