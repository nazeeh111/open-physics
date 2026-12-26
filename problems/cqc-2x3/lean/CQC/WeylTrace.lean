import CQC.CoverCoordinates
import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic.LinearCombination

/-! The complex characters of the cyclic group of order three. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

def omega : ℂ := ⟨-1/2, Real.sqrt 3/2⟩

def phase (k : B) : ℂ := ![1,omega,conj omega] k

theorem cube_relation : omega*omega = conj omega := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  apply Complex.ext <;> simp [omega] <;> nlinarith only [h]

theorem cube_pair : omega*conj omega = 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  apply Complex.ext <;> simp [omega] <;> nlinarith only [h]

theorem cube_sum : 1+omega+conj omega = 0 := by
  apply Complex.ext <;> simp [omega];ring

@[simp] theorem phase_zero : phase 0 = 1 := rfl
@[simp] theorem phase_one : phase 1 = omega := rfl
@[simp] theorem phase_two : phase 2 = conj omega := rfl

theorem digits (i : B) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i;decide

theorem phase_add (i j : B) : phase (i+j) = phase i*phase j := by
  have a : conj omega*omega = 1 := by rw [mul_comm,cube_pair]
  have b : conj omega*conj omega = omega := by
    rw [← map_mul,cube_relation,starRingEnd_self_apply]
  rcases digits i with rfl|rfl|rfl <;> rcases digits j with rfl|rfl|rfl <;>
    norm_num [cube_relation,cube_pair,a,b,show (1:B)+2 = 0 by decide,show (2:B)+1 = 0 by decide,
      show (2:B)+2 = 1 by decide] <;> rfl

theorem phase_neg (i : B) : phase (-i) = conj (phase i) := by
  rcases digits i with rfl|rfl|rfl <;>
    norm_num [show -(1:B) = 2 by decide,show -(2:B) = 1 by decide] <;> rfl

theorem phase_cancel (i : B) : phase i*phase (-i) = 1 := by
  rw [← phase_add,add_neg_cancel,phase_zero]

theorem phase_sum (b : B) (h : b ≠ 0) : ∑ i : B, phase (b*i) = 0 := by
  rw [Fin.sum_univ_three]
  rcases digits b with rfl|rfl|rfl
  · exact (h rfl).elim
  · norm_num [cube_sum]
  change 1+conj omega+omega = 0
  linear_combination cube_sum

theorem phase_real (k : B) : 2*(phase k).re = if k = 0 then 2 else -1 := by
  rcases digits k with rfl|rfl|rfl <;> norm_num [omega,show (2:B) ≠ 0 by decide]

end CQC.Cover.Weyl
end

/-! Clock operators in arbitrary unitary frames. An unbiased transition kills the three diagonal entries of each nonconstant mode. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

def clock (X : Frame B) (b : B) := inFrame X (diagonal (fun i => phase (b*i)))

theorem coords_clock (X : Frame B) (b : B) :
    coordinates X (clock X b) = diagonal (fun i => phase (b*i)) :=
  coordinates_inFrame _ _

theorem coords_star (X : Frame B) (M : Mat B) :
    coordinates X Mᴴ = (coordinates X M)ᴴ := by
  simp only [coordinates,star_eq_conjTranspose,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem coords_one (X : Frame B) : coordinates X 1 = 1 := by
  rw [coordinates,Matrix.mul_one,isometry]

theorem coords_scale (X : Frame B) (M : Mat B) (a : ℂ) :
    coordinates X (a • M) = a • coordinates X M := by
  rw [coordinates,coordinates,Matrix.mul_smul,Matrix.smul_mul]

@[simp] theorem clock_zero (X : Frame B) : clock X 0 = 1 := by
  apply coordinates_injective X
  rw [coords_clock,coords_one]
  ext i j : 1
  simp only [zero_mul,phase_zero,diagonal_apply,one_apply]

theorem clock_add (X : Frame B) (r s : B) :
    clock X r * clock X s = clock X (r+s) := by
  apply coordinates_injective X
  rw [coordinates_mul,coords_clock,coords_clock,coords_clock,diagonal_mul_diagonal]
  simp only [add_mul,phase_add]

theorem clock_star (X : Frame B) (b : B) : (clock X b)ᴴ = clock X (-b) := by
  apply coordinates_injective X
  rw [coords_star,coords_clock,coords_clock]
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [neg_mul,phase_neg]
  simp [diagonal_apply,h,Ne.symm h]

theorem clock_unit (X : Frame B) (b : B) :
    (clock X b)ᴴ * clock X b = 1 := by
  rw [clock_star,clock_add,neg_add_cancel,clock_zero]

theorem clock_flat {X Y : Frame B} (hp : unbiased X Y) {b : B} (hb : b ≠ 0) (i : B) :
    coordinates X (clock Y b) i i = 0 := by
  let W := star (X : Mat B) * (Y : Mat B)
  have e : coordinates X (clock Y b) = W * diagonal (fun j => phase (b*j)) * Wᴴ := by
    simp only [coordinates,clock,inFrame,W,star_eq_conjTranspose,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [e,Matrix.mul_apply]
  have a (j : B) : (W i j * phase (b*j)) * star (W i j) =
      ((1:ℂ)/3) * phase (b*j) := by
    have g : Complex.normSq (W i j) = 1/3 := by simpa [B] using hp i j
    rw [mul_right_comm]
    change W i j * conj (W i j) * _ = _
    rw [Complex.mul_conj,g]
    norm_num
  simp only [Matrix.mul_diagonal,conjTranspose_apply,a,← Finset.mul_sum,phase_sum b hb,mul_zero]

end CQC.Cover.Weyl
end

/-! Choosing the orientation directly, without dephasing or classifying Hadamard matrices. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

/-- The support of a zero-diagonal unitary of size three consists of
one cyclic shift. The phases of the nonzero entries need not be fixed. -/
theorem only_shifts {P : Mat B} (h : Pᴴ * P = 1) (d : ∀ i, P i i = 0) :
    ∃ r : B, r*r = 1 ∧ ∀ i j, P i j ≠ 0 → i = r+j := by
  have a : P 0 1 = 0 ∨ P 0 2 = 0 := by
    have e := congrArg (fun M : Mat B => M 1 2) h
    simpa [Matrix.mul_apply,Fin.sum_univ_three,d] using e
  have b : P 1 0 = 0 ∨ P 1 2 = 0 := by
    have e := congrArg (fun M : Mat B => M 0 2) h
    simpa [Matrix.mul_apply,Fin.sum_univ_three,d] using e
  have c : P 2 0 = 0 ∨ P 2 1 = 0 := by
    have e := congrArg (fun M : Mat B => M 0 1) h
    simpa [Matrix.mul_apply,Fin.sum_univ_three,d] using e
  have piv (j : B) := congrArg (fun M : Mat B => M j j) h
  rcases a with hx|hx
  · have hy : P 2 0 = 0 := c.resolve_right (by
      intro e
      simpa [Matrix.mul_apply,Fin.sum_univ_three,d,hx,e] using piv 1)
    have hz : P 1 2 = 0 := b.resolve_left (by
      intro e
      simpa [Matrix.mul_apply,Fin.sum_univ_three,d,hy,e] using piv 0)
    refine ⟨1,rfl,fun i j => ?_⟩
    rcases digits i with rfl|rfl|rfl <;> rcases digits j with rfl|rfl|rfl <;>
      intro h0 <;> first | decide | exact (h0 (d _)).elim | contradiction
  have hy : P 1 0 = 0 := b.resolve_right (by
    intro e
    simpa [Matrix.mul_apply,Fin.sum_univ_three,d,hx,e] using piv 2)
  have hz : P 2 1 = 0 := c.resolve_left (by
    intro e
    simpa [Matrix.mul_apply,Fin.sum_univ_three,d,hy,e] using piv 0)
  refine ⟨2,rfl,fun i j => ?_⟩
  rcases digits i with rfl|rfl|rfl <;> rcases digits j with rfl|rfl|rfl <;>
      intro h0 <;> first | decide | exact (h0 (d _)).elim | contradiction

structure Orientation (X Y : Frame B) (r : B) : Prop where
  sign : r*r = 1
  support : ∀ i j, coordinates X (clock Y 1) i j ≠ 0 → i = r+j

variable {X Y : Frame B} {r : B}

theorem choose_orientation (hp : unbiased X Y) : ∃ r, Orientation X Y r := by
  have hu : (coordinates X (clock Y 1))ᴴ * coordinates X (clock Y 1) = 1 := by
    rw [← coords_star,← coordinates_mul,clock_unit,coords_one]
  obtain ⟨r,e,s⟩ := only_shifts hu (clock_flat hp (by decide : (1:B) ≠ 0))
  exact ⟨r,e,s⟩

theorem Orientation.step (p : Orientation X Y r) (b : B) :
    clock X b * clock Y 1 = phase (b*r) • (clock Y 1 * clock X b) := by
  apply coordinates_injective X
  rw [coordinates_mul,coords_scale,coordinates_mul,coords_clock]
  ext i j : 1
  rw [diagonal_mul,smul_apply,mul_diagonal,smul_eq_mul]
  by_cases e : coordinates X (clock Y 1) i j = 0
  · rw [e,mul_zero,zero_mul,mul_zero]
  rw [p.support i j e,mul_add,phase_add]
  ring

theorem Orientation.swap (p : Orientation X Y r) (a b : B) :
    clock X b * clock Y a = phase (b*r*a) • (clock Y a * clock X b) := by
  have f (t : B) : t*2 = t+t := by rw [mul_two]
  rcases digits a with rfl|rfl|rfl
  · simp
  · simpa using p.step b
  change clock X b * clock Y (1+1) = phase (b*r*2) • (clock Y (1+1) * clock X b)
  rw [← clock_add,← Matrix.mul_assoc,p.step,Matrix.smul_mul,Matrix.mul_assoc,
    p.step,Matrix.mul_smul,smul_smul,← phase_add,← Matrix.mul_assoc,f]

theorem Orientation.standard (p : Orientation X Y r) (a b : B) :
    clock X b * clock Y (r*a) = phase (b*a) • (clock Y (r*a) * clock X b) := by
  rw [p.swap,show b*r*(r*a) = b*a by rw [mul_assoc,← mul_assoc r,p.sign,one_mul]]

end CQC.Cover.Weyl
end

/-! The Weyl multiplication law and trace orthogonality in a fixed orientation. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

abbrev Index := B × B

def mode (X Y : Frame B) (r : B) (i : Index) : Mat B :=
  phase (i.2*i.1) • (clock X i.1 * clock Y (r*i.2))

def power (i j : Index) := 2*(i.1*j.2-i.2*j.1)

variable {X Y : Frame B} {r : B}

theorem mode_zero (X Y : Frame B) (r : B) : mode X Y r 0 = 1 := by
  simp [mode]

theorem Orientation.reverse (h : Orientation X Y r) (a d : B) :
    clock Y (r*a) * clock X d = phase (-(d*a)) • (clock X d * clock Y (r*a)) := by
  rw [h.standard,smul_smul,← phase_add,neg_add_cancel,phase_zero,one_smul]

theorem Orientation.product (h : Orientation X Y r) (i j : Index) :
    mode X Y r i * mode X Y r j = phase (power i j) • mode X Y r (i+j) := by
  have e : i.2*i.1+(j.2*j.1+ -(j.1*i.2)) = power i j + (i+j).2*(i+j).1 := by
    simp only [power,Prod.fst_add,Prod.snd_add]
    have z' : (3:B)*(i.1*j.2) = 0 := by rw [show (3:B)=0 by decide,zero_mul]
    calc
      _ = 2*(i.1*j.2-i.2*j.1) + (i.2+j.2)*(i.1+j.1)-3*(i.1*j.2) := by ring
      _ = _ := by rw [z',sub_zero]
  unfold mode
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,← Matrix.mul_assoc (clock Y (r*i.2)),
    h.reverse,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,← Matrix.mul_assoc (clock X i.1),
    clock_add,clock_add,← mul_add]
  rw [smul_smul _ _ (_ * _),smul_smul,smul_smul,← phase_add,← phase_add,← phase_add]
  simp only [Prod.fst_add,Prod.snd_add] at e ⊢
  rw [e]

theorem Orientation.adjoint (h : Orientation X Y r) (i : Index) :
    (mode X Y r i)ᴴ = mode X Y r (-i) := by
  rw [mode,mode,conjTranspose_smul,conjTranspose_mul,clock_star,clock_star,← mul_neg,
    h.reverse,smul_smul,Complex.star_def,← phase_neg,← phase_add]
  simp only [Prod.fst_neg,Prod.snd_neg]
  have e : -(i.2*i.1) + -(-i.1 * -i.2) = -i.2 * -i.1 := by
    calc
      _ = -i.2 * -i.1 - 3*(i.1*i.2) := by ring
      _ = _ := by rw [show (3:B) = 0 by decide,zero_mul,sub_zero]
  rw [e]

theorem frame_trace (X : Frame B) (M : Mat B) : trace (coordinates X M) = trace M := by
  rw [coordinates,trace_mul_cycle,onto,Matrix.one_mul]

theorem Orientation.traceless (h : Orientation X Y r) (hp : unbiased X Y)
    {i : Index} (hi : i ≠ 0) : trace (mode X Y r i) = 0 := by
  rw [mode,trace_smul]
  suffices g : trace (clock X i.1 * clock Y (r*i.2)) = 0 by rw [g,smul_zero]
  rw [← frame_trace X,coordinates_mul,coords_clock]
  by_cases e : i.2 = 0
  · have b : i.1 ≠ 0 := fun h1 => hi (Prod.ext h1 e)
    rw [e,mul_zero,clock_zero,coords_one,Matrix.mul_one,trace_diagonal,phase_sum _ b]
  have d : r*i.2 ≠ 0 := by
    intro hx
    apply e
    rw [← one_mul i.2,← h.sign,mul_assoc,hx,mul_zero]
  rw [trace]
  apply sum_eq_zero
  intro j _
  simp only [Matrix.diag_apply,diagonal_mul,clock_flat hp d,mul_zero]

end CQC.Cover.Weyl
end

/-! A normalized trace expansion for arbitrary complex qutrit matrices. A Hermitian input supplies the conjugation rule. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

variable {X Y : Frame B} {r : B}

def component (X Y : Frame B) (r : B) (M : Mat B) (i : Index) :=
  trace ((mode X Y r i)ᴴ * M)/3

def synth (X Y : Frame B) (r : B) (x : Index → ℂ) :=
  ∑ i, x i • mode X Y r i

theorem power_zero (i : Index) : power (-i) i = 0 := by
  simp only [power,Prod.fst_neg,Prod.snd_neg]
  ring

theorem Orientation.inner (h : Orientation X Y r) (hp : unbiased X Y) (i j : Index) :
    trace ((mode X Y r i)ᴴ * mode X Y r j) = if i = j then 3 else 0 := by
  rw [h.adjoint,h.product,trace_smul]
  by_cases e : i = j
  · subst j
    rw [neg_add_cancel,mode_zero,power_zero,phase_zero,one_smul,trace_one,if_pos rfl]
    norm_num [B]
  rw [if_neg e,h.traceless hp (by intro g;exact e (neg_add_eq_zero.mp g)),smul_zero]

theorem Orientation.decode (h : Orientation X Y r) (hp : unbiased X Y) (x : Index → ℂ)
    (i : Index) : component X Y r (synth X Y r x) i = x i := by
  simp only [component,synth,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,
    h.inner hp,smul_eq_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
  ring

theorem Orientation.surj (h : Orientation X Y r) (hp : unbiased X Y) :
    Function.Surjective (synth X Y r) := by
  let F : (Index → ℂ) →ₗ[ℂ] Mat B := {
    toFun := synth X Y r
    map_add' := fun x y => by simp only [synth,Pi.add_apply,add_smul,sum_add_distrib]
    map_smul' := fun a x => by simp only [synth,Pi.smul_apply,smul_eq_mul,smul_sum,
      smul_smul,RingHom.id_apply] }
  have d : Module.finrank ℂ (Index → ℂ) = Module.finrank ℂ (Mat B) := by
    rw [Module.finrank_pi,Module.finrank_matrix]
    simp [Index,B]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d (f := F)).mp
  intro x y e
  funext i
  rw [← h.decode hp x i,← h.decode hp y i]
  exact congrArg (fun M => component X Y r M i) e

theorem Orientation.expand (h : Orientation X Y r) (hp : unbiased X Y) (M : Mat B) :
    M = ∑ i, component X Y r M i • mode X Y r i := by
  obtain ⟨x,rfl⟩ := h.surj hp M
  simp only [h.decode hp]
  rfl

theorem Orientation.real (h : Orientation X Y r) {M : Mat B} (hm : M.IsHermitian)
    (i : Index) : component X Y r M (-i) = conj (component X Y r M i) := by
  rw [component,component,map_div₀,map_ofNat,h.adjoint,neg_neg,
    ← Complex.star_def,← Matrix.trace_conjTranspose,conjTranspose_mul,hm.eq,
    conjTranspose_conjTranspose,trace_mul_comm]

end CQC.Cover.Weyl
end

/-! Hermitian coefficients and the original eigenvalues in either oriented basis. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

def fourier (r : B) (a : B → ℝ) (j : B) : ℂ :=
  (∑ i, phase (-(r*j)*i) * (a i:ℂ))/3

theorem fourier_neg (r : B) (a : B → ℝ) (j : B) :
    fourier r a (-j) = conj (fourier r a j) := by
  rw [fourier,fourier,map_div₀,map_sum,map_ofNat]
  simp only [map_mul,← phase_neg,Complex.conj_ofReal,mul_neg,neg_neg,neg_mul]

theorem character_orthogonal {r : B} (hr : r*r = 1) (i k : B) :
    (∑ j, phase (-(r*j)*k)*phase (r*j*i)) = if i = k then 3 else 0 := by
  have e (j : B) : phase (-(r*j)*k)*phase (r*j*i) = phase (r*(i-k)*j) := by
    rw [← phase_add]
    congr 1
    ring
  simp_rw [e]
  by_cases h : i = k
  · subst i; simp [B]
  rw [if_neg h]
  apply phase_sum
  intro hc
  have hh : i-k = 0 := by rw [← one_mul (i-k),← hr,mul_assoc,hc,mul_zero]
  exact h (sub_eq_zero.mp hh)

theorem invert {r : B} (hr : r*r = 1) (a : B → ℝ) (i : B) :
    ∑ j, fourier r a j*phase (r*j*i) = (a i : ℂ) := by
  unfold fourier
  simp only [div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  have t (k : B) :
      (∑ j, phase (-(r*j)*k)*(a k:ℂ)*phase (r*j*i)) =
        (if i = k then 3 else 0) * (a k:ℂ) := by
    simp_rw [mul_right_comm _ (a k:ℂ)]
    rw [← sum_mul,character_orthogonal hr]
  simp only [t,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  ring

theorem character_read {r : B} (hr : r*r = 1) (a : B → ℝ) (t : B) :
    ∑ j, fourier r a j*phase (j*t) = (a (r*t) : ℂ) := by
  have e (j : B) : r*j*(r*t) = j*t := by
    rw [mul_mul_mul_comm r j r t,hr,one_mul]
  simpa only [e] using invert hr a (r*t)

theorem diagonal_expand {X : Frame B} {a : B → ℝ} {U : Mat B}
    (h : Resolves U X a) {r : B} (hr : r*r = 1) :
    U = ∑ j, fourier r a j • clock X (r*j) := by
  apply coordinates_injective X
  rw [coordinates_sum,show coordinates X U = diagR a from h]
  ext i k : 1
  by_cases e : i = k
  · subst k
    simp only [diagR,diagonal_apply_eq,Matrix.sum_apply,coords_scale,coords_clock,
      smul_apply,smul_eq_mul]
    exact (invert hr a i).symm
  simp [Matrix.sum_apply,coords_scale,coords_clock,diagR,diagonal_apply,e]

theorem first_axis {X : Frame B} {a : B → ℝ} {U : Mat B} (h : Resolves U X a) (Y : Frame B)
    (r : B) : U = ∑ j, fourier 1 a j • mode X Y r (j,0) := by
  simpa only [mode,zero_mul,mul_zero,phase_zero,one_smul,clock_zero,Matrix.mul_one,one_mul]
    using diagonal_expand h (r := 1) rfl

theorem second_axis {Y : Frame B} {a : B → ℝ} {U : Mat B} (h : Resolves U Y a) (X : Frame B)
    {r : B} (hr : r*r = 1) : U = ∑ j, fourier r a j • mode X Y r (0,j) := by
  simpa only [mode,mul_zero,phase_zero,one_smul,clock_zero,Matrix.one_mul]
    using diagonal_expand h hr

end CQC.Cover.Weyl
end

/-! Real traces of Hermitian words use only integral Weyl weights. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

def winding : List Index → B
  | [] => 0
  | i :: t => power i t.sum + winding t

theorem power_swap (i j : Index) : power i j = -power j i := by
  unfold power
  ring

variable {X Y : Frame B} {r : B}

theorem Orientation.forward (h : Orientation X Y r) (t : List Index) :
    (t.map (mode X Y r)).prod = phase (winding t) • mode X Y r t.sum := by
  induction t with
  | nil => simp [winding,mode_zero]
  | cons i t ih =>
    rw [List.map_cons,List.prod_cons,ih,Matrix.mul_smul,h.product,smul_smul,
      ← phase_add,add_comm (winding t),winding,List.sum_cons]

theorem Orientation.backward (h : Orientation X Y r) (t : List Index) :
    (t.map (mode X Y r)).reverse.prod = phase (-winding t) • mode X Y r t.sum := by
  induction t with
  | nil => simp [winding,mode_zero]
  | cons i t ih =>
    rw [List.map_cons,List.reverse_cons,List.prod_append,List.prod_singleton,ih,
      Matrix.smul_mul,h.product,smul_smul,← phase_add,power_swap,winding,List.sum_cons,
      neg_add,add_comm (-winding t),add_comm t.sum]

def doubleCos (t : List Index) : ℤ :=
  if t.sum = 0 then (if winding t = 0 then 2 else -1) else 0

theorem phase_pair (k : B) : phase k + phase (-k) =
    ((if k = 0 then (2:ℤ) else -1):ℂ) := by
  rw [phase_neg]
  apply Complex.ext
  · have ha := phase_real k
    split <;> rename_i hc <;> simp [hc] at ha ⊢ <;> linarith
  · split <;> simp

theorem Orientation.double_trace (h : Orientation X Y r) (hp : unbiased X Y) (t : List Index) :
    trace (t.map (mode X Y r)).prod + trace (t.map (mode X Y r)).reverse.prod =
      3*(doubleCos t : ℂ) := by
  rw [h.forward,h.backward,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    ← add_mul,phase_pair,doubleCos]
  by_cases e : t.sum = 0
  · rw [if_pos e,e,mode_zero,trace_one,mul_comm]
    norm_num [B]
  rw [if_neg e,h.traceless hp e,Int.cast_zero,mul_zero,mul_zero]

end CQC.Cover.Weyl
end

/-! Multilinear expansion of traces for arbitrary families of Hermitian letters. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

variable {A : Type} {D : A → Type} [∀ a, Fintype (D a)]
    (idx : ∀ a, D a → Index) (cost : ∀ a, D a → ℂ)

def sumWords : List A → (List Index → ℂ) → ℂ
  | [], f => f []
  | a::t, f => ∑ j : D a, cost a j * sumWords t (fun l => f (idx a j::l))

theorem sumWords_scale (t : List A) (k : ℂ) (f : List Index → ℂ) :
    sumWords idx cost t (fun l => k * f l) = k * sumWords idx cost t f := by
  induction t generalizing f with
  | nil => rfl
  | cons a t ih =>
    rw [sumWords,sumWords,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [ih (fun l => f (idx a j :: l)),mul_left_comm]

def pairedTrace (P Q : Mat B) (t : List (Mat B)) :=
  trace (P*t.prod) + trace (t.reverse.prod*Q)

theorem paired_cons (P Q F : Mat B) (t : List (Mat B)) :
    pairedTrace P Q (F::t) = pairedTrace (P*F) (F*Q) t := by
  simp only [pairedTrace,List.prod_cons,List.reverse_cons,List.prod_append,
    List.prod_singleton,List.prod_nil,Matrix.one_mul,Matrix.mul_assoc]

variable {X Y : Frame B} {r : B} {M : A → Mat B}

theorem sumWords_eval (hs : ∀ a, M a = ∑ i, cost a i • mode X Y r (idx a i))
    (t : List A) (P Q : Mat B) :
    pairedTrace P Q (t.map M) =
      sumWords idx cost t (fun l => pairedTrace P Q (l.map (mode X Y r))) := by
  induction t generalizing P Q with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,paired_cons,sumWords,hs a]
    have hl : ∀ j : D a,
        (fun l : List Index => pairedTrace P Q ((idx a j :: l).map (mode X Y r))) =
        (fun l => pairedTrace (P*mode X Y r (idx a j)) (mode X Y r (idx a j)*Q)
          (l.map (mode X Y r))) := by
      intro j;funext l;exact paired_cons P Q _ _
    simp_rw [hl,← ih]
    simp only [pairedTrace,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
      trace_sum,trace_smul,smul_eq_mul,mul_add,sum_add_distrib]

theorem paired_real (hm : ∀ a, (M a).IsHermitian) (t : List A) :
    pairedTrace 1 1 (t.map M) = 2 * ((trace (t.map M).prod).re : ℂ) := by
  have hh : ((t.map M).prod)ᴴ = (t.map M).reverse.prod := by
    simp only [conjTranspose_list_prod,List.map_map,Function.comp_def,fun x => (hm x).eq]
  rw [pairedTrace,Matrix.one_mul,Matrix.mul_one,← hh,trace_conjTranspose,Complex.star_def]
  apply Complex.ext <;> simp
  ring

theorem Orientation.trace_formula (h : Orientation X Y r) (hp : unbiased X Y)
    (hm : ∀ a, (M a).IsHermitian) (hs : ∀ a, M a = ∑ i, cost a i • mode X Y r (idx a i))
    (t : List A) :
    2 * ((trace (t.map M).prod).re : ℂ) =
      3 * sumWords idx cost t (fun l => (doubleCos l : ℂ)) := by
  rw [← paired_real hm,sumWords_eval idx cost hs,← sumWords_scale]
  congr 1
  funext l
  simpa only [pairedTrace,Matrix.one_mul,Matrix.mul_one] using h.double_trace hp l

end CQC.Cover.Weyl
end
