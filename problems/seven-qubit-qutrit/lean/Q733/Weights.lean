import Q733.Labels

/-! Pauli eigenvalues of the linear combination of channels used for the
dimension bounds. -/

namespace Q733.Binary
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

lemma sum_symbols (f : Label → ℂ) :
    ∑ q ∈ symbols, f q = ∑ i : Site, ∑ a, f (atSite i a) := by
  have e : (∑ q ∈ symbols, f q) = ∑ u : Atom, f (first u) :=
    sum_image (s:=univ) (f:=f) (g:=first) (fun _ _ _ _ h => inj_first h)
  exact e.trans (Fintype.sum_prod_type (fun u : Atom => f (first u)))

lemma sum_one (p : Label) :
    ∑ q ∈ symbols, comm q p = 21-4*(wt p:ℂ) := by
  refine (sum_symbols (fun q => comm q p)).trans ?_
  simp only [local_sum,Finset.sum_sub_distrib, ← Finset.mul_sum,wt,Nat.cast_sum]
  simp only [sum_const,card_univ,Site,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

lemma sum_doubles (f : Label → ℂ) :
    ∑ q ∈ doubles, f q =
      ∑ i : Site, ∑ j : Site, if i < j then
        ∑ a, ∑ b, f (atSite i a+atSite j b) else 0 := by
  have e : (∑ q ∈ doubles, f q) = ∑ u ∈ ordered, f (second u) :=
    sum_image (s:=ordered) (f:=f) (g:=second) inj_second
  refine e.trans ?_
  rw [ordered,sum_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [h,second]

lemma sum_two (p : Label) :
    aggregate p = 2 * ∑ q ∈ doubles, comm q p := by
  let g (i j : Site) := ∑ a, ∑ b, comm (atSite i a + atSite j b) p
  have symm (i j : Site) : g i j = g j i := by
    unfold g
    rw [sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    exact congrArg (fun q => comm q p) (add_comm _ _)
  have pair (i j : Site) : (if i=j then 0 else g i j) =
      (if i < j then g i j else 0) + (if j < i then g j i else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le]
    · simp [h]
    · simp [h,h.ne.symm,not_lt.mpr h.le,symm j i]
  have sub : (∑ q ∈ doubles, comm q p) =
      ∑ i, ∑ j, if i < j then g i j else 0 := sum_doubles (fun q => comm q p)
  change (∑ i,∑ j, if i=j then 0 else g i j) = _
  rw [sub, two_mul]
  simp only [pair, sum_add_distrib]
  have t : (∑ i, ∑ j, if j < i then g j i else 0) =
      (∑ i, ∑ j, if i < j then g i j else 0) :=
    Finset.sum_comm
  rw [t]

def singles : Op →ₗ[ℂ] Op := ∑ q ∈ symbols, sand q
def pairs : Op →ₗ[ℂ] Op := ∑ q ∈ doubles, sand q

def balanceMap : Op →ₗ[ℂ] Op :=
  (10:ℂ) • LinearMap.id + (4:ℂ) • singles + (2:ℂ) • pairs -
  (4:ℂ) • (spinMap + singles.comp spinMap)

def coeffWeight (p : Label) : ℕ :=
  if wt p ≤ 1 then 3 else if wt p ≤ 3 then 1 else 0

lemma sum_conjugate (S : Finset Label) (p : Label) :
    (∑ q ∈ S, sand q) (W p) = (∑ q ∈ S, comm q p) • W p := by
  rw [LinearMap.sum_apply,Finset.sum_smul]
  exact Finset.sum_congr rfl fun q _ => conjugate q p

lemma singles_W (p : Label) : singles (W p) = (21-4*(wt p:ℂ)) • W p := by
  rw [← sum_one]
  exact sum_conjugate symbols p

lemma pairs_W (p : Label) :
    (2:ℂ) • pairs (W p) = aggregate p • W p := by
  rw [pairs, sum_conjugate, smul_smul, ← sum_two]

lemma balance_W (p : Label) : balanceMap (W p) =
    ((128:ℂ) * (coeffWeight p : ℂ)) • W p := by
  have hspin : spinMap (W p) = (-1:ℂ)^wt p • W p := reflect_W p
  simp only [balanceMap,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,LinearMap.comp_apply,pairs_W, hspin, map_smul, singles_W,
    smul_smul,← add_smul,← sub_smul]
  congr 1
  rw [aggregate_eval,coeffWeight]
  have ht := bound p
  generalize wt p = n at *
  interval_cases n <;> norm_num

theorem balance_expansion (P : Op) :
    balanceMap P = ∑ p, ((coeffWeight p:ℂ)*coeff P p) • W p := by
  apply smul_right_injective _ (by norm_num : (128:ℂ)≠0)
  change (128:ℂ) • balanceMap P = (128:ℂ) • (∑ p, ((coeffWeight p:ℂ)*coeff P p) • W p)
  rw [← map_smul, ← inverse P, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, balance_W, smul_smul, smul_smul]
  have h (u v : ℂ) : v * (128 * u) = 128 * (u * v) := by ring
  rw [h]

end
end Q733.Binary
