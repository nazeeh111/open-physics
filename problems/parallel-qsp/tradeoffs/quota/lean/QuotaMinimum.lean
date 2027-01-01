import QuotaExchange

/-!
# A minimum on the quota boundary

For the endpoint model the admissible rows form a finite nonempty family.
A least forward value on the low class is attained with equality in the
quota. It is also a least endpoint cost across both classes.
-/

noncomputable section
open Finset
namespace Quota
namespace Probes

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {H p : ℝ} (P : Probes α H)
variable {m d : ℕ} {S G : Finset α} {i j : α}

theorem improve (ij : i ≠ j) (xi : i ∉ S) (xj : j ∉ S)
    (order : P.l i * P.r j < P.l j * P.r i) (pos : 0 < P.U (insert j S)) :
    P.U (insert i S) < P.U (insert j S) := by
  rw [P.factor_insert ij.symm xj xi, insert_comm i j S] at pos
  rw [P.factor_insert ij xi xj, P.factor_insert ij.symm xj xi, insert_comm i j S]
  apply mul_lt_mul_of_pos_right order
  refine lt_of_le_of_ne (mul_nonneg (P.left_nonneg _) (P.right_nonneg _)) ?_
  intro h
  rw [← h, mul_zero] at pos
  exact lt_irrefl _ pos

theorem quota_tight (size : 2*m ≤ Fintype.card α) (group : G.card = 2*d+1)
    (gap : H < p) (low : P.Low m G d p)
    (row : S.card = m) (adm : hits G S ≤ d) (best : P.Low m G d (P.U S)) :
    hits G S = d := by
  have hm := P.proper_quota (by omega) gap low
  by_contra ne
  have less : hits G S < d := lt_of_le_of_ne adm ne
  obtain ⟨i,hi⟩ : (G \ S).Nonempty := by
    have t := card_sdiff_add_card_inter G S
    rw [inter_comm] at t
    unfold hits at less
    exact card_pos.mp (by omega)
  obtain ⟨j,hj⟩ : (S \ G).Nonempty := by
    have t := card_sdiff_add_card_inter S G
    unfold hits at less
    exact card_pos.mp (by omega)
  obtain ⟨ig,ix⟩ := mem_sdiff.mp hi
  obtain ⟨js,jg⟩ := mem_sdiff.mp hj
  let A := S.erase j
  have ni : i ∉ A := fun h => ix (mem_erase.mp h).2
  have nj : j ∉ A := not_mem_erase _ _
  have same : insert j A = S := insert_erase js
  have a : hits G A = hits G S := (hits_insert_out (S := A) jg).symm.trans
    (congrArg (hits G) same)
  have row' : (insert i A).card = m := by
    rw [card_insert_of_not_mem ni, ← card_insert_of_not_mem nj, same, row]
  have low' : hits G (insert i A) ≤ d := by
    rw [hits_insert_in ig ni, a]
    omega
  have gt := P.H_nonneg.trans_lt (gap.trans_le (low S row adm))
  have pos : 0 < P.U (insert j A) := by rw [same]; exact gt
  have order := P.strict_prefix size group gap low ig jg
  have hi' := P.improve (fun e : i = j => jg (e ▸ ig)) ni nj order pos
  rw [same] at hi'
  exact not_le_of_gt hi' (best _ row' low')

/-- The class minimum and the global endpoint minimum have the same witness.
Here p may be any certified strict lower bound, including a nonoptimal one. -/
theorem boundary_minimum (size : 2*m ≤ Fintype.card α)
    (group : G.card = 2*d+1) (gap : H < p) (low : P.Low m G d p) :
    ∃ S : Finset α, S.card = m ∧ hits G S = d ∧
      P.Low m G d (P.U S) ∧ P.endpoint S = P.U S ∧
      IsLeast (P.endpoint '' {A : Finset α | A.card = m}) (P.U S) := by
  have hm := P.proper_quota (by omega) gap low
  have outside : m-d ≤ Gᶜ.card := by rw [card_compl]; omega
  obtain ⟨A,ca,ha⟩ := row_with_hits hm.le (by omega : d ≤ G.card) outside
  let rows := (univ.powersetCard m).filter (fun B => hits G B ≤ d)
  have mem (B : Finset α) : B ∈ rows ↔ B.card = m ∧ hits G B ≤ d := by
    simp [rows,mem_powersetCard]
  have live : rows.Nonempty := ⟨A,(mem A).mpr ⟨ca,ha.le⟩⟩
  obtain ⟨S,hs,minimal⟩ := exists_min_image rows P.U live
  obtain ⟨row,q⟩ := (mem S).mp hs
  have best : P.Low m G d (P.U S) :=
    fun B cb hb => minimal B ((mem B).mpr ⟨cb,hb⟩)
  exact ⟨S,row,P.quota_tight size group gap low row q best,best,
    P.exact_minimum size group.le (gap.trans_le (low S row q)) best row rfl⟩

/-- The usual balanced parameterization. Strictness over H suffices.
Only the all-right comparison is used in transferring this bound. -/
theorem balanced_transfer {j : ℕ} (hm : 0 < m)
    (size : Fintype.card α = 2*m ∨ Fintype.card α = 2*m+1)
    (group : G.card+1 = 2*j) (gap : H < p)
    (low : P.Low m G (j-1) p) : P.swap.High m G (j-1) p := by
  intro B row q
  exact P.transfer_at_boundary (by omega) hm (by omega)
    (P.all_right.trans gap.le) low row q

/-- A strict two-class certificate produces an exact endpoint minimizer
at one of the two quota boundaries, with the corresponding probes.
The two pairs need not have any relation to one another. -/
theorem balanced_minimum (Q : Probes α H) (size : 2*m ≤ Fintype.card α)
    (balanced : Fintype.card α ≤ 2*m+1) (gap : H < p) (both : P.Both Q m G d p) :
    ∃ (T : Probes α H) (A : Finset α),
      ((T = P ∧ hits G A = d) ∨ (T = Q ∧ hits G A = d+1)) ∧
      A.card = m ∧ p ≤ T.U A ∧ T.endpoint A = T.U A ∧
      IsLeast (T.endpoint '' {B : Finset α | B.card = m}) (T.U A) := by
  obtain ⟨hm, h⟩ := P.normal_form Q size balanced gap both
  rcases h with ⟨eq,ok⟩ | ⟨eq,ok⟩
  · obtain ⟨A, row, cut, _, e, v⟩ := P.boundary_minimum size eq gap ok.1
    exact ⟨P,A,Or.inl ⟨rfl,cut⟩,row,ok.1 _ row cut.le,e,v⟩
  · obtain ⟨A, row, cut, _, e, v⟩ := Q.boundary_minimum size eq gap ok.1
    have t : hits G A = d+1 := by have := hits_parts G A; omega
    exact ⟨Q,A,Or.inr ⟨rfl,t⟩,row,ok.1 _ row cut.le,e,v⟩

/-- Each supplied factor bound dominates the two evaluations. The actual
cost then inherits the proposed bound even away from the endpoint setting. -/
theorem factor_lower (size : 2*m ≤ Fintype.card α) (group : G.card ≤ 2*d+1)
    (gap : H < p) (low : P.Low m G d p) (M : Finset α → ℝ)
    (left_bound : ∀ A, (∏ i ∈ A, P.l i) ≤ M A)
    (right_bound : ∀ A, (∏ i ∈ A, P.r i) ≤ M A)
    (row : S.card = m) : p ≤ M S * M Sᶜ := by
  have pos := (P.left_nonneg S).trans (left_bound S)
  rcases le_or_gt (hits G S) d with q|q
  · exact (low S row q).trans (mul_le_mul (left_bound S) (right_bound Sᶜ)
      (P.right_nonneg Sᶜ) pos)
  · exact (P.transfer size group gap low row q).trans
      (mul_le_mul (right_bound S) (left_bound Sᶜ) (P.left_nonneg Sᶜ) pos)

/-- When each factor bound is realized at one of the probes, the endpoint
objective is exactly the product of the two independent factor maxima. -/
theorem endpoint_eq (M : Finset α → ℝ)
    (peaks : ∀ A, M A = max (∏ i ∈ A, P.l i) (∏ i ∈ A, P.r i))
    (full : M univ = H) (S : Finset α) : P.endpoint S = M S * M Sᶜ := by
  have eq : H = max (∏ i, P.l i) (∏ i, P.r i) := full.symm.trans (peaks univ)
  refine (congrArg (fun v => max v (max (P.U S) (P.V S))) eq).trans ?_
  unfold U V
  rw [← prod_mul_prod_compl S P.l, ← prod_mul_prod_compl S P.r,
    peaks S, peaks Sᶜ, max_mul_of_nonneg _ _ ((P.left_nonneg Sᶜ).trans (le_max_left _ _)),
    mul_max_of_nonneg _ _ (P.left_nonneg S), mul_max_of_nonneg _ _ (P.right_nonneg S)]
  rw [max_comm ((∏ i ∈ S, P.r i) * ∏ i ∈ Sᶜ, P.l i)
    ((∏ i ∈ S, P.r i) * ∏ i ∈ Sᶜ, P.r i)]
  rw [max_max_max_comm]

end Probes
end Quota
