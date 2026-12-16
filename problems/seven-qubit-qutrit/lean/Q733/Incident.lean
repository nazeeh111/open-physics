import Q733.Bound

/-! A spin-reversed transition estimate at an arbitrary physical site.
The split channel is diagonalized on Pauli labels, before taking traces
against a rank-three projection. No condition on purity is used. -/

namespace Q733.Binary
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] doubles symbols

def onSite (i : Site) (S : Finset Label) := S.filter (fun p => cell p i = 1)
def offSite (i : Site) (S : Finset Label) := S.filter (fun p => cell p i ≠ 1)
def conjugations (S : Finset Label) : Op →ₗ[ℂ] Op := ∑ q ∈ S, sand q

def axial (p : Label) (i : Site) := (3:ℂ)-4*(cell p i:ℂ)
def residual (p : Label) (i : Site) := 21-4*(wt p:ℂ)-axial p i

lemma single_on (p : Label) (i : Site) :
    ∑ q ∈ onSite i symbols, comm q p = axial p i := by
  rw [onSite, sum_filter, sum_symbols]
  have h (j : Site) : (∑ a, if cell (atSite j a) i = 1 then comm (atSite j a) p else 0)
      = if i=j then axial p j else 0 := by
    by_cases e : i=j
    · subst j
      simp [cell_one, local_sum, axial]
    simp [cell_one,e]
  simp only [h, sum_ite_eq, mem_univ, if_true]

lemma single_off (p : Label) (i : Site) :
    ∑ q ∈ offSite i symbols, comm q p = residual p i := by
  have h : (∑ q ∈ onSite i symbols, comm q p) +
      (∑ q ∈ offSite i symbols, comm q p) = ∑ q ∈ symbols, comm q p :=
    sum_filter_add_sum_filter_not _ (fun q => cell q i = 1) _
  rw [single_on,sum_one] at h
  exact eq_sub_of_add_eq' h

lemma pair_on (p : Label) (i : Site) :
    ∑ q ∈ onSite i doubles, comm q p = axial p i * residual p i := by
  let f := axial p
  have edge (j k : Site) :
      (if j<k then ∑ a, ∑ b, if cell (atSite j a + atSite k b) i = 1 then
          comm (atSite j a + atSite k b) p else 0 else 0) =
      (if i=j then (if j<k then f j*f k else 0) else 0) +
      (if i=k then (if j<k then f k*f j else 0) else 0) := by
    by_cases e : j<k
    · have c (a b) := pair_cell e.ne a b i
      by_cases a : i=j
      · subst j
        simp only [c,e,e.ne, true_or,if_pos,if_true,if_false,comm_sum,
          ← Finset.mul_sum,← Finset.sum_mul,local_sum,f,axial,add_zero]
      by_cases b : i=k
      · subst k
        simp only [c,e,a,or_true,if_pos,if_true,if_false,comm_sum,
          ← Finset.mul_sum,← Finset.sum_mul,local_sum,f,axial,zero_add]
        ring
      simp [e,c,a,b]
    simp [e]
  rw [onSite, sum_filter, sum_doubles]
  simp only [edge, sum_add_distrib]
  rw [Finset.sum_comm (f:=fun j k : Site =>
      if i=j then (if j<k then f j*f k else 0) else 0)]
  simp only [sum_ite_eq,mem_univ,if_true,← sum_add_distrib]
  have e (j : Site) :
      (if i < j then f i*f j else 0) + (if j < i then f i*f j else 0) =
      f i*f j - if i=j then f i*f i else 0 := by
    rcases lt_trichotomy i j with q|q|q
    · simp [q,not_lt.mpr q.le,q.ne]
    · subst j; simp
    · simp [q,not_lt.mpr q.le,q.ne.symm]
  have g : ∑ j, f j = 21-4*(wt p:ℂ) := by
    simp [f,axial,Finset.sum_sub_distrib,← Finset.mul_sum,wt,Site]
    ring
  simp only [e, sum_sub_distrib,sum_ite_eq,mem_univ,if_true,← Finset.mul_sum,g]
  simp only [residual,mul_sub,f]

lemma pair_off (p : Label) (i : Site) :
    2 * (∑ q ∈ offSite i doubles, comm q p) =
      aggregate p - 2 * (axial p i * residual p i) := by
  have h : (∑ q ∈ onSite i doubles, comm q p) +
      (∑ q ∈ offSite i doubles, comm q p) = ∑ q ∈ doubles, comm q p :=
    sum_filter_add_sum_filter_not _ (fun q => cell q i = 1) _
  rw [pair_on] at h
  rw [sum_two,← h,mul_add,add_sub_cancel_left]

def incidentMap (i : Site) : Op →ₗ[ℂ] Op :=
  (6:ℂ) • LinearMap.id + (2:ℂ) • conjugations (offSite i symbols) +
  (2:ℂ) • conjugations (offSite i doubles) +
  (2:ℂ) • ((conjugations (onSite i doubles) -
                   conjugations (offSite i symbols)).comp spinMap)

def incidentWeight (i : Site) (p : Label) : ℕ :=
  if wt p = cell p i then 3 else if wt p ≤ cell p i + 2 then 1 else 0

lemma incident_eigen (p : Label) (i : Site) :
    incidentMap i (W p) = ((128:ℂ) * (incidentWeight i p:ℂ)) • W p := by
  have hspin : spinMap (W p) = (-1:ℂ)^wt p • W p := reflect_W p
  have hc (S : Finset Label) : conjugations S (W p) = (∑ q ∈ S, comm q p) • W p :=
    sum_conjugate S p
  simp only [incidentMap,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,LinearMap.comp_apply,hspin,map_smul,hc,smul_smul,
    ← add_smul,← sub_smul,single_off,pair_off,pair_on]
  congr 1
  rw [aggregate_eval,incidentWeight,residual,axial]
  have ht : wt p ≤ 6 + cell p i := by
    rw [wt,← Finset.sum_erase_add _ _ (mem_univ i)]
    have h : ∑ j ∈ (univ.erase i), cell p j ≤ ∑ _j ∈ (univ.erase i), 1 :=
      sum_le_sum (fun j _ => by unfold cell; split <;> decide)
    have u : ∑ _j ∈ (univ.erase i), (1:ℕ) = 6 := by
      simp [Finset.card_erase_of_mem (mem_univ i),Site]
    exact Nat.add_le_add_right (h.trans_eq u) _
  have hi : cell p i ≤ wt p :=
    single_le_sum (f:=cell p) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have he : cell p i ≤ 1 := by unfold cell; split <;> decide
  generalize wt p = m at *
  generalize cell p i = t at *
  interval_cases t <;> interval_cases m <;> norm_num

theorem incident_expansion (i : Site) (A : Op) :
    incidentMap i A = ∑ p, ((incidentWeight i p:ℂ)*coeff A p) • W p := by
  apply smul_right_injective _ (by norm_num : (128:ℂ)≠0)
  change (128:ℂ) • incidentMap i A =
    (128:ℂ) • (∑ p, ((incidentWeight i p:ℂ)*coeff A p) • W p)
  rw [← map_smul, ← inverse A, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, incident_eigen, smul_smul, smul_smul]
  have h (u v : ℂ) : v * (128 * u) = 128 * (u * v) := by ring
  rw [h]

variable {V : Frame 3}

def siteMass (i : Site) (V : Frame 3) :=
  ∑ q : Label, (incidentWeight i q:ℝ)*alpha V q

lemma siteMass_lower (i : Site) (hV : Vᴴ * V = 1) :
    27 + (∑ q ∈ offSite i symbols, alpha V q) +
         (∑ q ∈ offSite i doubles, alpha V q) ≤ siteMass i V := by
  let f := fun q => (incidentWeight i q:ℝ)*alpha V q
  have ha (p : Label) : 0 ≤ f p :=
    mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
  have hu : (0:Label) ∉ offSite i symbols ∪ offSite i doubles := by
    intro h
    rcases mem_union.mp h with h | h
    · exact symbol_not_zero (mem_filter.mp h).1
    · exact double_not_zero (mem_filter.mp h).1
  have hd : Disjoint (offSite i symbols) (offSite i doubles) :=
    disjoint_low.mono (filter_subset _ _) (filter_subset _ _)
  have h0 : f 0 = 27 := by
    simp [f,alpha_zero hV,incidentWeight,(wt_zero 0).mpr rfl,cell]
    norm_num
  have h1 (q : Label) (hq : q ∈ offSite i symbols) : f q = alpha V q := by
    have h := symbols_wt (mem_filter.mp hq).1
    have t : cell q i = 0 := by
      have n : cell q i ≠ 1 := (mem_filter.mp hq).2
      by_cases e : q.1 i = 0 ∧ q.2 i = 0
      · exact if_pos e
      exact (n (if_neg e)).elim
    simp [f,incidentWeight,h,t]
  have h2 (q : Label) (hq : q ∈ offSite i doubles) : f q = alpha V q := by
    have h := doubles_wt (mem_filter.mp hq).1
    have t : cell q i = 0 := by
      have n : cell q i ≠ 1 := (mem_filter.mp hq).2
      by_cases e : q.1 i = 0 ∧ q.2 i = 0
      · exact if_pos e
      exact (n (if_neg e)).elim
    simp [f,incidentWeight,h,t]
  have h := sum_le_sum_of_subset_of_nonneg (f:=f)
    (subset_univ (insert (0:Label) (offSite i symbols ∪ offSite i doubles)))
    (fun p _ _ => ha p)
  rw [sum_insert hu,sum_union hd,h0,sum_congr rfl h1,sum_congr rfl h2,← add_assoc] at h
  exact h

def shadowSum (V : Frame 3) (S : Finset Label) : ℝ :=
  ∑ q ∈ S, mean V (sand q (spinMap (proj V)))

lemma mean_shadowSum (V : Frame 3) (S : Finset Label) :
    mean V (conjugations S (spinMap (proj V))) = shadowSum V S := by
  rw [conjugations, LinearMap.sum_apply, mean_sum]
  rfl

lemma siteMass_eq (i : Site) (hV : Vᴴ * V = 1) :
    siteMass i V = 18 + 2 * (∑ q ∈ offSite i symbols, beta V q) +
      2 * (∑ q ∈ offSite i doubles, beta V q) +
      2 * (shadowSum V (onSite i doubles) - shadowSum V (offSite i symbols)) := by
  have m : mean V (incidentMap i (proj V)) = siteMass i V := by
    rw [incident_expansion,mean_sum]
    exact sum_congr rfl fun q _ => mean_weighted V q (incidentWeight i q)
  have b (S : Finset Label) :
      mean V (conjugations S (proj V)) = ∑ p ∈ S, beta V p :=
    mean_beta V S (conjugations S) rfl
  have s6 (X : Op) : mean V ((6:ℂ) • X) = 6 * mean V X := by
    simpa only [Nat.cast_ofNat] using mean_smul V 6 X
  have s2 (X : Op) : mean V ((2:ℂ) • X) = 2 * mean V X := by
    simpa only [Nat.cast_ofNat] using mean_smul V 2 X
  rw [← m]
  simp only [incidentMap,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,LinearMap.comp_apply,mean_add,mean_sub,s6,s2,b,mean_proj hV,
    mean_shadowSum]
  norm_num

lemma site_bound_scalar {a b c d e f g : ℝ}
    (h1 : 27+a+b ≤ c) (h2 : c = 18+2*d+2*e+2*(f-g))
    (ha : a=3*d) (hb : b=3*e) (hd : 0 ≤ d) (he : 0 ≤ e) (hg : 0 ≤ g) :
    3/2 ≤ f/3 := by linarith

/-- The sum of the squared spin-reversed transition norms of the
54 weight-two labels meeting i, divided by three, is at least 3/2. -/
theorem spin_incident (i : Site) (hV : Vᴴ * V = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p) :
    3/2 ≤ shadowSum V (onSite i doubles)/3 := by
  apply site_bound_scalar (siteMass_lower i hV) (siteMass_eq i hV)
  · rw [Finset.mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hw := symbols_wt (mem_filter.mp hp).1
    simpa only [Nat.cast_ofNat] using scalar_mass (h p (by omega) (by omega))
  · rw [Finset.mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hw := doubles_wt (mem_filter.mp hp).1
    simpa only [Nat.cast_ofNat] using scalar_mass (h p (by omega) (by omega))
  · exact sum_nonneg fun p _ => beta_pos V p
  · exact sum_nonneg fun p _ => beta_pos V p
  · exact sum_nonneg fun p _ => shadow_pos V p

end
end Q733.Binary
