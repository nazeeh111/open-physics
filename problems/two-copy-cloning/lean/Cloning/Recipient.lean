import Cloning.Wires

/-! # Selecting a coordinate of disagreement

The receiver of a selected coordinate is the only player whose response
changes its pulled-back projector. Thus the selected tests can be put in
the same coordinates even when the full challenges use different gates. -/

namespace Cloning.Game
open scoped Kronecker
open Matrix
noncomputable section

variable {n m : ℕ}

def takeSite (b : Q) (u : Bool) : Mat Site := if u then wire b else 1

def portion (b : Q) (u v : Bool) : Mat (World n m) :=
  place (takeSite b u) (takeSite b v)

lemma portion_proj (b : Q) (u v : Bool) :
    projection (portion (n := n) (m := m) b u v) := by
  have h (w : Bool) : projection (takeSite b w) := by
    unfold takeSite
    split
    · exact wire_proj b
    · exact projection_one
  exact place_projection (h u) (h v)

lemma absorb {x : X} {b : Q} {u v : Bool}
    (h : u = true → x.1 = b) (k : v = true → x.2 = b) :
    check (n := n) (m := m) x * portion b u v = check x := by
  have f (a : Q) (w : Bool) (e : w = true → a = b) :
      wire a * takeSite b w = wire a := by
    cases w
    · exact Matrix.mul_one _
    · rw [e rfl]
      exact (wire_proj b).2
  rw [place_check, portion, place_mul, f _ _ h, f _ _ k]

def overlapCost (u v : Bool) : ℝ :=
  (if u then 1/4 else 1) * (if v then 1/4 else 1)

lemma portion_product (u v : Bool) :
    portion (n := n) (m := m) 0 u v * portion 1 u v * portion 0 u v =
      overlapCost u v • portion 0 u v := by
  have h (w : Bool) : takeSite 0 w * takeSite 1 w * takeSite 0 w =
      (if w then 1/4 else 1 : ℝ) • takeSite 0 w := by
    cases w
    · simp [takeSite]
    · exact wire_product
  unfold portion
  rw [place_mul, place_mul, h, h, place_smul_left, place_smul_right, smul_smul]
  rfl

lemma sites_alice (u : Bool) (r s a b c d : Q) :
    takeSite 0 u ((r,a),b) ((s,c),d) =
      (if b = d then 1 else 0 : ℂ) * (if u then phi r a * star (phi s c)
       else if (r,a) = (s,c) then 1 else 0) := by
  cases u <;> simp [takeSite, wire, test, Matrix.one_apply]
  split_ifs <;> first | rfl | tauto

lemma sites_bob (u : Bool) (r s a b c d : Q) :
    takeSite 1 u ((r,a),b) ((s,c),d) =
      (if a = c then 1 else 0 : ℂ) * (if u then phi r b * star (phi s d)
       else if (r,b) = (s,d) then 1 else 0) := by
  cases u <;> simp [takeSite, wire, test, Matrix.one_apply]
  split_ifs <;> first | rfl | tauto

def costSite (u : Bool) (r s a c : Q) : ℂ :=
  if u then phi r a * star (phi s c) else if (r,a) = (s,c) then 1 else 0

def smallCost {k : ℕ} (u v : Bool) (r s : X) (p q : Player k) : ℂ :=
  costSite u r.1 s.1 p.1 q.1 * costSite v r.2 s.2 p.2.1 q.2.1 *
    (if p.2.2 = q.2.2 then 1 else 0)

lemma entry_a (u v : Bool) (r s : X) (a c : Player n) (b d : Player m) :
    portion 0 u v (r,a,b) (s,c,d) = smallCost u v r s a c * (if b = d then 1 else 0) := by
  obtain ⟨b1,b2,b3⟩ := b
  obtain ⟨d1,d2,d3⟩ := d
  rw [portion, place_entries, sites_alice, sites_alice]
  simp only [smallCost, costSite, Prod.mk.injEq]
  by_cases h : b1 = d1 <;> by_cases k : b2 = d2 <;> by_cases l : b3 = d3 <;>
    simp [h,k,l,mul_assoc]

lemma entry_b (u v : Bool) (r s : X) (a c : Player n) (b d : Player m) :
    portion 1 u v (r,a,b) (s,c,d) = smallCost u v r s b d * (if a = c then 1 else 0) := by
  obtain ⟨a1,a2,a3⟩ := a
  obtain ⟨c1,c2,c3⟩ := c
  rw [portion, place_entries, sites_bob, sites_bob]
  simp only [smallCost, costSite, Prod.mk.injEq]
  by_cases h : a1 = c1 <;> by_cases k : a2 = c2 <;> by_cases l : a3 = c3 <;>
    simp [h,k,l,mul_assoc]

theorem commute_a (V : Mat (Player m)) (u v : Bool) :
    portion (n := n) 0 u v * both 1 V = both 1 V * portion 0 u v := by
  ext ⟨r,a,b⟩ ⟨s,c,d⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single_of_mem (s,c,b) (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem (r,a,d) (Finset.mem_univ _)]
  · simp [entry_a, both, mul_comm]
  · rintro ⟨t,e,f⟩ _ hn
    simp only [entry_a, both, Matrix.one_apply]
    by_cases ht : r = t <;> by_cases hp : a = e <;> by_cases hq : f = d <;>
      simp_all [eq_comm]
  · rintro ⟨t,e,f⟩ _ hn
    simp only [entry_a, both, Matrix.one_apply]
    by_cases ht : t = s <;> by_cases hp : e = c <;> by_cases hq : b = f <;>
      simp_all [eq_comm]

theorem commute_b (U : Mat (Player n)) (u v : Bool) :
    portion (m := m) 1 u v * both U 1 = both U 1 * portion 1 u v := by
  ext ⟨r,a,b⟩ ⟨s,c,d⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single_of_mem (s,a,d) (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem (r,c,b) (Finset.mem_univ _)]
  · simp [entry_b, both, mul_comm]
  · rintro ⟨t,e,f⟩ _ hn
    simp only [entry_b, both, Matrix.one_apply]
    by_cases ht : r = t <;> by_cases hp : b = f <;> by_cases hq : e = c <;>
      simp_all [eq_comm]
  · rintro ⟨t,e,f⟩ _ hn
    simp only [entry_b, both, Matrix.one_apply]
    by_cases ht : t = s <;> by_cases hp : f = d <;> by_cases hq : a = e <;>
      simp_all [eq_comm]

lemma both_tensor (A : Mat (Player n)) (B : Mat (Player m)) :
    both A B = (1 : Mat X) ⊗ₖ (A ⊗ₖ B) := by
  ext ⟨r,a,b⟩ ⟨s,c,d⟩
  simp [both, one_apply, mul_assoc]

lemma both_mul (A C : Mat (Player n)) (B D : Mat (Player m)) :
    both A B * both C D = both (A*C) (B*D) := by
  simp only [both_tensor, ← mul_kronecker_mul, Matrix.one_mul]

lemma joint_unitary {A : Mat (Player n)} {B : Mat (Player m)}
    (ha : reversible A) (hb : reversible B) : reversible (both A B) := by
  refine ⟨?_, joint_isometry ha hb⟩
  rw [both_tensor, adj_tensor, adj_tensor, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, ha.1, hb.1, one_kronecker_one, one_kronecker_one]

variable {I : Type*} [Fintype I] [DecidableEq I]
def pullback (W P : Mat I) := W.conjTranspose * P * W

lemma pull_mul {W : Mat I} (h : reversible W) (P Q : Mat I) :
    pullback W P * pullback W Q = pullback W (P * Q) := by
  unfold pullback
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W W.conjTranspose, h.1, Matrix.one_mul]

lemma pull_proj {W P : Mat I} (h : reversible W) (g : projection P) :
    projection (pullback W P) := by
  constructor
  · unfold pullback
    rw [conjTranspose_mul, conjTranspose_mul, g.1, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc]
  · rw [pull_mul h, g.2]

lemma pull_idle {D : Mat I} (h : reversible D) (W P : Mat I)
    (hh : P * D = D * P) :
    pullback (D * W) P = pullback W P := by
  unfold pullback
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P D, hh, Matrix.mul_assoc D, ← Matrix.mul_assoc D.conjTranspose,
    h.2, Matrix.one_mul]

lemma idle_one {k : ℕ} : reversible (1 : Mat (Player k)) := by simp [reversible]

lemma disregard_b {A : Mat (Player n)} {B : Mat (Player m)} (hb : reversible B)
    (u v : Bool) : pullback (both A B) (portion 0 u v) =
      pullback (both A 1) (portion (m := m) 0 u v) := by
  have h := pull_idle (joint_unitary idle_one hb) (both A 1) _ (commute_a B u v)
  rwa [both_mul, Matrix.one_mul, Matrix.mul_one] at h

lemma disregard_a {A : Mat (Player n)} {B : Mat (Player m)} (ha : reversible A)
    (u v : Bool) : pullback (both A B) (portion 1 u v) =
      pullback (both 1 B) (portion (n := n) 1 u v) := by
  have h := pull_idle (joint_unitary ha idle_one) (both 1 B) _ (commute_b A u v)
  rwa [both_mul, Matrix.one_mul, Matrix.mul_one] at h

end
end Cloning.Game
