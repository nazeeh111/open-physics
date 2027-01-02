import SmallLoss
import Reserves

/-!
# One protected packet

All occurrences are on the unit interval in normalized coordinates.
We use a finite charge at a zero to avoid extended real subtraction.
A zero still forces the corresponding product to vanish.
-/

noncomputable section
open Finset Real
namespace Alignment
namespace Vanish

def capped (L z : ℝ) : ℝ := if z = 0 then L+1 else -log z

def cost (I : Finset ℕ) (L : ℝ) (f : ℕ → ℝ) : ℝ := ∑ i ∈ I, capped L (f i)

variable {I U R F : Finset ℕ} {L z α : ℝ} {f : ℕ → ℝ} {k n q a B : ℕ}

theorem local_nonneg (h : 0 ≤ L) (a : 0 ≤ z) (b : z ≤ 1) : 0 ≤ capped L z := by
  unfold capped
  split
  · linarith only [h]
  next hi =>
    have v := log_le_log (lt_of_le_of_ne a (Ne.symm hi)) b
    rw [log_one] at v
    exact neg_nonneg.mpr v

theorem local_heavy (h : 0 ≤ L) (a : 0 ≤ z) (b : z ≤ 3/4) :
    log (4/3) ≤ capped L z := by
  unfold capped
  split
  · linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]
  next hi =>
    have v := log_le_log (lt_of_le_of_ne a (Ne.symm hi)) b
    rw [show (4/3:ℝ) = (3/4)⁻¹ by norm_num,log_inv]
    exact neg_le_neg v

theorem local_deficit (h : 0 ≤ L) (a : 0 ≤ z) :
    1-z^2 ≤ 2*capped L z := by
  unfold capped
  split
  next hi => rw [hi]; linarith only [h]
  next hi =>
    have v := log_le_sub_one_of_pos (pow_pos (lt_of_le_of_ne a (Ne.symm hi)) 2)
    rw [log_pow,Nat.cast_ofNat] at v
    linarith only [v]

theorem local_smooth (L : ℝ) (h : 1/2 ≤ z) :
    loss (1-z^2) = capped L z := by
  have a : 0 < z := by linarith only [h]
  rw [loss,capped,if_neg a.ne',sub_sub_cancel,log_pow,Nat.cast_ofNat]
  ring

theorem cost_mono (h : 0 ≤ L) (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ 1)
    (a : F ⊆ U) (b : U ⊆ I) : cost F L f ≤ cost U L f :=
  sum_le_sum_of_subset_of_nonneg a fun i hi _ =>
    local_nonneg h (hf i (b hi)).1 (hf i (b hi)).2

theorem cost_nonneg (h : 0 ≤ L) (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ 1)
    (a : U ⊆ I) : 0 ≤ cost U L f :=
  sum_nonneg fun i hi => local_nonneg h (hf i (a hi)).1 (hf i (a hi)).2

theorem cost_full (h : 0 ≤ L) (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ 1)
    (hP : ∏ i ∈ I, f i ≤ exp (-L)) : L ≤ cost I L f := by
  by_cases zero : ∃ i ∈ I, f i = 0
  · obtain ⟨i,hi,z⟩ := zero
    have a := cost_mono h hf (singleton_subset_iff.mpr hi) (Subset.rfl : I ⊆ I)
    rw [cost,sum_singleton,capped,if_pos z] at a
    exact (le_add_of_nonneg_right zero_le_one).trans a
  have nz : ∀ i ∈ I, f i ≠ 0 := fun i hi v => zero ⟨i,hi,v⟩
  have p : 0 < ∏ i ∈ I, f i :=
    prod_pos fun i hi => lt_of_le_of_ne (hf i hi).1 (Ne.symm (nz i hi))
  have t := (log_le_iff_le_exp p).mpr hP
  rw [log_prod _ _ nz] at t
  have a : cost I L f = ∑ i ∈ I, -log (f i) :=
    sum_congr rfl fun i hi => if_neg (nz i hi)
  rw [a,sum_neg_distrib]
  linarith only [t]

theorem cost_product (L : ℝ) (hf : ∀ i ∈ I, 0 ≤ f i) :
    ∏ i ∈ I, f i ≤ exp (-cost I L f) := by
  rw [cost,← sum_neg_distrib,exp_sum]
  refine prod_le_prod hf ?_
  intro i hi
  unfold capped
  split
  next h => exact h.le.trans (exp_pos _).le
  next h =>
    rw [neg_neg,exp_log (lt_of_le_of_ne (hf i hi) (Ne.symm h))]

theorem charged (h : 0 ≤ L) (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ 1)
    (sub : F ⊆ U) (u : U ⊆ I) (size : F.card = B)
    (cover : ∀ i ∈ F, f i ≤ 3/4) :
    B * log (4/3) ≤ cost U L f := by
  have z : ∑ _ ∈ F, log (4/3) ≤ cost F L f := sum_le_sum fun i hi =>
    local_heavy h (hf i (u (sub hi))).1 (cover i hi)
  rw [sum_const,size,nsmul_eq_mul] at z
  exact z.trans (cost_mono h hf sub u)

theorem paid (h : 0 ≤ L) (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ 1)
    (sub : F ⊆ U) (u : U ⊆ I)
    (cover : 56*z ≤ ∑ i ∈ F, (1-(f i)^2)) :
    z ≤ cost U L f/28 := by
  have q : ∑ i ∈ F, (1-(f i)^2) ≤ ∑ i ∈ F, 2*capped L (f i) :=
    sum_le_sum fun i hi => local_deficit h (hf i (u (sub hi))).1
  rw [← mul_sum] at q
  change _ ≤ 2*cost F L f at q
  linarith only [cover,q,cost_mono h hf sub u]

def fraction (q n a : ℕ) : ℝ := ((q-a:ℕ):ℝ)/(n-a:ℕ)

theorem division_size (hk : 2 ≤ k) (hq : a < q) (lo : k*q ≤ n) :
    q ≤ n ∧ a < n := by
  have t : q ≤ n := (Nat.le_mul_of_pos_left q (by omega : 0 < k)).trans lo
  exact ⟨t,hq.trans_le t⟩

theorem fraction_bounds (hk : 2 ≤ k) (hq : a < q) (lo : k*q ≤ n)
    (hi : n < k*(q+1)) :
    0 ≤ fraction q n a ∧ fraction q n a ≤ 1/k ∧ fraction q n a ≤ 1/2 ∧
    1/(k:ℝ)-fraction q n a ≤ ((a:ℝ)+1)/(k*q) := by
  have qn := (division_size hk hq lo).2
  have K : (2:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by linarith only [K]
  have m : (a:ℝ)+1 ≤ q := by exact_mod_cast (show a+1 ≤ q by omega)
  have N : (n:ℝ)-a > 0 := sub_pos.mpr (by exact_mod_cast qn)
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have q0 : (0:ℝ) < q := by linarith only [m,a0]
  have l : (k:ℝ)*q ≤ n := by exact_mod_cast lo
  have r : (n:ℝ) ≤ (k:ℝ)*(q+1)-1 := by
    have p : (n:ℝ)+1 ≤ (k:ℝ)*(q+1) := by exact_mod_cast (show n+1 ≤ k*(q+1) by omega)
    linarith only [p]
  have f : fraction q n a = ((q:ℝ)-a)/(n-a) := by
    unfold fraction
    rw [Nat.cast_sub hq.le,Nat.cast_sub qn.le]
  have h : fraction q n a ≤ 1/(k:ℝ) := by
    rw [f]
    apply (div_le_div_iff₀ N k0).mpr
    linarith only [l,mul_le_mul_of_nonneg_right K a0,a0]
  refine ⟨by unfold fraction; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    h,h.trans (one_div_le_one_div_of_le (by norm_num) K),?_⟩
  rw [f]
  have u := mul_le_mul_of_nonneg_left r q0.le
  have v := mul_le_mul_of_nonneg_left l (show 0 ≤ (a:ℝ)+1 by linarith only [a0])
  have z := mul_le_mul_of_nonneg_left m a0
  have t : (q:ℝ)*(n-a-k*((q:ℝ)-a)) ≤ ((a:ℝ)+1)*(n-a) := by
    linarith only [u,v,z,q0]
  field_simp
  apply (div_le_div_iff₀ (mul_pos k0 N) (mul_pos k0 q0)).mpr
  linarith only [mul_le_mul_of_nonneg_left t k0.le]

theorem combine (hα : 0 ≤ α) (half : α ≤ 1/2) {A R F : ℝ} (hA : 0 ≤ A)
    (full : L ≤ R+A) (rem : α*R ≤ F+14*(A/28)) : α*L ≤ A+F := by
  linarith only [mul_le_mul_of_nonneg_left full hα,mul_le_mul_of_nonneg_right half hA,rem]

theorem equal_degree_correction {k q : ℝ} (h : 2 ≤ k) (p : 1 ≤ q) (b : ℝ) :
    (k-1)*q*b/(k*q-1) = (1-1/k)*b + (1-1/k)*b/(k*q-1) := by
  have k0 : 0 < k := by linarith only [h]
  have n : 0 < k*q-1 := by nlinarith only [h,p]
  field_simp
  ring

/-- A packet in the range where the reserve leaves room. The normalizing
function g may be zero at any of the tests. -/
theorem large_packet (g : ℕ → ℝ → ℝ) (a b c : ℕ → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, 0 ≤ b i) (hc : ∀ i ∈ I, 0 ≤ c i)
    (hg : ∀ i ∈ I, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ g i x ∧ g i x ≤ 1)
    (lip : ∀ i ∈ I, ∀ x y : ℝ, g i x - g i y ≤ 2*|x-y|)
    (shape_eq : ∀ i ∈ I, ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      shape (a i) (b i) (c i) x = 1-(g i x)^2)
    (hk : 2 ≤ k) (hq : 8*B+168 < q)
    (lo : k*q ≤ I.card) (hi : I.card < k*(q+1))
    (hL : 0 ≤ L) (hB : L ≤ k*(B*log (4/3)))
    (hprod : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∏ i ∈ I, g i x ≤ exp (-L)) :
    ∃ S ⊆ I, S.card = q ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (1/(k:ℝ)-(8*B+169)/(k*q))*L ≤ cost S L (fun i => g i x) := by
  obtain ⟨A,ai,ca,hA⟩ := cells I g B lip
  let J := I \ A
  have ji : J ⊆ I := sdiff_subset
  obtain ⟨G,gj,cg,hG⟩ := coefficient_reserve
    (fun i hi => ha i (ji hi)) (fun i hi => hb i (ji hi)) (fun i hi => hc i (ji hi))
  let K := A ∪ G
  have ak : A ⊆ K := subset_union_left
  have gk : G ⊆ K := subset_union_right
  have ki : K ⊆ I := union_subset ai (gj.trans ji)
  have ck : K.card ≤ 8*B+168 :=
    (card_union_le A G).trans (Nat.add_le_add ca cg)
  have ck' : K.card < q := by omega
  let W := I \ K
  have wi : W ⊆ I := sdiff_subset
  have cw : W.card = I.card-K.card := card_sdiff ki
  have size : q-K.card ≤ W.card := by
    have h := (division_size hk ck' lo).1
    omega
  let P i := curve (a i) (b i) (c i)
  obtain ⟨F,fw,cf,v⟩ := uniform_round P (fun _ _ => curve_degree _ _ _) size
  have dis : Disjoint K F := by
    rw [disjoint_left]
    exact fun i h u => (mem_sdiff.mp (fw u)).2 h
  refine ⟨K ∪ F,union_subset ki (fw.trans wi),?_,?_⟩
  · rw [card_union_of_disjoint dis,cf]
    omega
  intro x hx hy
  let f i := g i x
  have hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ 1 := fun i h => hg i h x hx hy
  let z := fraction q I.card K.card
  obtain ⟨z0,z1,z2,zd⟩ := fraction_bounds hk ck' lo hi
  have ce : (K.card:ℝ)+1 ≤ 8*(B:ℝ)+169 := by
    exact_mod_cast (show K.card+1 ≤ 8*B+169 by omega)
  have er := div_le_div_of_nonneg_right ce (show (0:ℝ) ≤ k*q by positivity)
  have c1 : 1/(k:ℝ)-(8*B+169)/(k*q) ≤ z := by
    unfold z
    linarith only [er,zd]
  refine (mul_le_mul_of_nonneg_right c1 hL).trans ?_
  have su : cost (K ∪ F) L f = cost K L f + cost F L f := sum_union dis
  rw [su]
  rcases hA x hx hy with ⟨D,da,cd,heavy⟩|light
  · have K0 : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
    have b0 := charged hL hf (da.trans ak) ki cd heavy
    have t : 1/(k:ℝ)*L ≤ B*log (4/3) := by
      rw [one_div,inv_mul_le_iff₀ K0]
      exact hB
    exact ((mul_le_mul_of_nonneg_right z1 hL).trans (t.trans b0)).trans
      (le_add_of_nonneg_right (cost_nonneg hL hf (fw.trans wi)))
  · let M := cost K L f/28
    have k0 := cost_nonneg hL hf ki
    have e : ∀ i ∈ I, (P i).eval x = 1-(f i)^2 := by
      intro i h
      unfold P
      rw [curve_eval]
      exact shape_eq i h x hx hy
    have wc : ∀ i ∈ W, 1/2 ≤ f i := by
      intro i h
      exact light i (wi h) (fun u => (mem_sdiff.mp h).2 (ak u))
    have safe : ∀ i ∈ W, 0 ≤ (P i).eval x ∧ (P i).eval x ≤ 3/4 ∧ (P i).eval x ≤ M := by
      intro i h
      have wj : i ∈ J := mem_sdiff.mpr ⟨wi h,fun u => (mem_sdiff.mp h).2 (ak u)⟩
      have ng : i ∉ G := fun u => (mem_sdiff.mp h).2 (gk u)
      have bound := hG i wj ng x hx hy
      have cf' : 56*(1-(f i)^2) ≤ ∑ j ∈ G, (1-(f j)^2) := by
        have h₁ := shape_eq i (wi h) x hx hy
        rw [h₁] at bound
        refine bound.trans_eq ?_
        exact sum_congr rfl fun j hj => shape_eq j (ki (gk hj)) x hx hy
      rw [e i (wi h)]
      obtain ⟨r,s⟩ := hf i (wi h)
      exact ⟨by nlinarith only [r,s],by nlinarith only [wc i h],paid hL hf gk ki cf'⟩
    have loss_eq : ∀ i ∈ W, loss ((P i).eval x) = capped L (f i) := by
      intro i h
      rw [e i (wi h)]
      exact local_smooth L (wc i h)
    have rem := v x M (div_nonneg k0 (by norm_num)) safe
    rw [sum_congr rfl loss_eq,sum_congr rfl
      (show ∀ i ∈ F, loss ((P i).eval x) = capped L (f i) from
        fun i h => loss_eq i (fw h)),cw] at rem
    have full := cost_full hL hf (hprod x hx hy)
    have partition : cost W L f + cost K L f = cost I L f := sum_sdiff ki
    exact combine z0 z2 k0 (full.trans_eq partition.symm) rem

/-- The small-packet branch needs no reserve. -/
theorem one_packet (g : ℕ → ℝ → ℝ) (a b c : ℕ → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, 0 ≤ b i) (hc : ∀ i ∈ I, 0 ≤ c i)
    (hg : ∀ i ∈ I, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ g i x ∧ g i x ≤ 1)
    (lip : ∀ i ∈ I, ∀ x y : ℝ, g i x - g i y ≤ 2*|x-y|)
    (shape_eq : ∀ i ∈ I, ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      shape (a i) (b i) (c i) x = 1-(g i x)^2)
    (hk : 2 ≤ k) (hq : 0 < q)
    (lo : k*q ≤ I.card) (hi : I.card < k*(q+1))
    (hL : 0 ≤ L) (hB : L ≤ k*(B*log (4/3)))
    (hprod : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∏ i ∈ I, g i x ≤ exp (-L)) :
    ∃ S ⊆ I, S.card = q ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ∏ i ∈ S, g i x ≤ exp (-((1/(k:ℝ)-(8*B+169)/(k*q))*L)) := by
  rcases le_or_gt q (8*B+168) with small|big
  · have qn : q ≤ I.card := (Nat.le_mul_of_pos_left q (by omega : 0 < k)).trans lo
    obtain ⟨S,si,size⟩ := exists_subset_card_eq qn
    refine ⟨S,si,size,?_⟩
    intro x hx hy
    have K0 : (0:ℝ) < k := Nat.cast_pos.mpr (show 0 < k by omega)
    have Q0 : (0:ℝ) < q := Nat.cast_pos.mpr hq
    have a0 : (q:ℝ) ≤ 8*B+169 := by exact_mod_cast (show q ≤ 8*B+169 by omega)
    have t : 1/(k:ℝ) ≤ (8*B+169)/(k*q) := by
      apply (div_le_div_iff₀ K0 (mul_pos K0 Q0)).mpr
      linarith only [mul_le_mul_of_nonneg_left a0 K0.le]
    have f : ∏ i ∈ S, g i x ≤ ∏ _ ∈ S, (1:ℝ) := prod_le_prod
      (fun i h => (hg i (si h) x hx hy).1) (fun i h => (hg i (si h) x hx hy).2)
    rw [prod_const_one] at f
    exact f.trans (one_le_exp_iff.mpr (neg_nonneg.mpr
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr t) hL)))
  · obtain ⟨S,si,size,v⟩ := large_packet g a b c ha hb hc hg lip shape_eq hk big lo hi hL hB hprod
    refine ⟨S,si,size,?_⟩
    intro x hx hy
    exact (cost_product (f := fun i => g i x) L
      (fun i h => (hg i (si h) x hx hy).1)).trans
      (exp_le_exp.mpr (neg_le_neg (v x hx hy)))

end Vanish
end Alignment
