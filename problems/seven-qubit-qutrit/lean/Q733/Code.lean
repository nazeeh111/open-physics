import Q733.Transfer

/-! Spin reversal of a three-column code. Low tests can have nonzero
scalar values. Only the weight-two tests are needed in this module. -/

namespace Q733.Binary
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 1000000

abbrev Encoding := Fin 3 → Col
abbrev Scalar := Matrix Unit Unit ℂ

structure Detects (V : Encoding) (r : Label → ℂ) : Prop where
  iso : ∀ i j, (V i)ᴴ * V j = if i = j then 1 else 0
  test : ∀ p, wt p = 2 → ∀ i j, (V i)ᴴ * W p * V j =
      if i = j then r p • (1:Scalar) else 0

lemma conjugated_zero {x z : Col} {M : Op} (h : xᴴ * M * z = 0)
    (realM : Mᴴ = Mᵀ) : xᵀ * M * (zᴴ)ᵀ = 0 := by
  have t := congrArg (fun A : Scalar => (Aᴴ)ᵀ) h
  simpa only [Matrix.conjTranspose_mul, Matrix.transpose_mul, realM,
    Matrix.conjTranspose_conjTranspose, Matrix.transpose_transpose,
    Matrix.conjTranspose_zero, Matrix.transpose_zero] using t

lemma flip_zero {x z : Col} {p : Label} (h : xᴴ * W p * z = 0) :
    (flip x)ᴴ * W p * flip z = 0 := by
  have hh : (W omega)ᴴ * W p * W omega = comm omega p • W p := by
    rw [← conjugate omega p, adj, trans, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  unfold flip
  rw [Matrix.conjTranspose_mul,conj_back]
  calc
    _ = xᵀ * ((W omega)ᴴ * W p * W omega) * (zᴴ)ᵀ := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by
      rw [hh,Matrix.mul_smul,Matrix.smul_mul,conjugated_zero h (adj p),smul_zero]

lemma killed {x z : Col} (h : xᴴ * z = 0)
    (t : ∀ p, wt p = 2 → xᴴ * W p * z = 0) :
    xᴴ * channel (outer z) = 0 := by
  rw [channel_apply,Matrix.mul_add, Matrix.mul_smul,outer,
      ← Matrix.mul_assoc,h,Matrix.zero_mul,smul_zero,zero_add,Matrix.mul_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  split
  · exact Matrix.mul_zero _
  · next hij =>
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
        t _ (wt_pair hij a b),Matrix.zero_mul,Matrix.zero_mul]

lemma selfadj (z : Col) : (channel (outer z))ᴴ = channel (outer z) := by
  have h (p : Label) : (W p * outer z * (W p)ᴴ)ᴴ = W p * outer z * (W p)ᴴ := by
    simp only [outer,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hs : (outer z)ᴴ = outer z := by
    simp only [outer,Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have he (i j : Site) :
      (if i=j then (0:Op) else ∑ a, ∑ b,
        W (atSite i a+atSite j b)*outer z*(W (atSite i a+atSite j b))ᴴ)ᴴ =
      (if i=j then (0:Op) else ∑ a, ∑ b,
        W (atSite i a+atSite j b)*outer z*(W (atSite i a+atSite j b))ᴴ) := by
    split <;> simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_sum,h]
  rw [channel_apply,Matrix.conjTranspose_add, Matrix.conjTranspose_smul,hs]
  simp only [Matrix.conjTranspose_sum,he,star_ofNat]

variable {V : Encoding} {r : Label → ℂ}

theorem third : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k := by decide +kernel

lemma common_channel (h : Detects V r) (i j : Fin 3) :
    transfer (outer (V i)) = transfer (outer (V j)) := by
  apply depends_low
  intro p hp
  rw [coeff_outer, coeff_outer]
  rcases hp with hp|hp
  · rw [(wt_zero p).mp hp, W_zero,Matrix.conjTranspose_one,Matrix.mul_one,
      Matrix.mul_one,h.iso,h.iso,if_pos rfl,if_pos rfl]
  rw [adj,trans,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
      h.test p hp,h.test p hp,if_pos rfl,if_pos rfl]

/-- The weighted spin pairing vanishes even for nonzero scalar tests.
With our ordered sums, the middle operator is twice the paper's H. -/
theorem spin_pairing (h : Detects V r) (i j : Fin 3) :
    (V i)ᴴ * transfer (outer (V 0)) * flip (V j) = 0 := by
  obtain ⟨k,hik,hjk⟩ := third i j
  have left := killed (x:=V i) (z:=V k) ((h.iso i k).trans (if_neg hik))
    (fun p hp => (h.test p hp i k).trans (if_neg hik))
  have flip_ortho : (flip (V j))ᴴ * flip (V k) = 0 := by
    have e : (V j)ᴴ * W 0 * V k = 0 := by
      rw [W_zero, Matrix.mul_one, h.iso, if_neg hjk]
    simpa only [W_zero,Matrix.mul_one] using flip_zero e
  have e := killed flip_ortho (fun p hp => flip_zero ((h.test p hp j k).trans (if_neg hjk)))
  have right : channel (outer (flip (V k))) * flip (V j) = 0 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      selfadj,Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose e
  rw [common_channel h 0 k, transfer_apply, flip_outer, Matrix.mul_add,
    left,zero_add,Matrix.mul_assoc,right,Matrix.mul_zero]

theorem pure_orthogonal (h : Detects V r) (purity : ∀ p, wt p=2 → r p=0)
    (i j : Fin 3) : (V i)ᴴ * flip (V j) = 0 := by
  have ht : coeff (outer (V 0)) 0 = 1 := by
    rw [coeff_outer, W_zero, Matrix.conjTranspose_one, Matrix.mul_one, h.iso,
        if_pos rfl, Matrix.one_apply,if_pos rfl]
  have hw (p : Label) (hp : wt p=2) : coeff (outer (V 0)) p = 0 := by
    rw [coeff_outer,adj,trans,Matrix.mul_smul,Matrix.smul_mul,h.test p hp,
      if_pos rfl,purity p hp,zero_smul,smul_zero,Matrix.zero_apply]
  have e := spin_pairing h i j
  rw [flat _ hw ht,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at e
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

end
end Q733.Binary
