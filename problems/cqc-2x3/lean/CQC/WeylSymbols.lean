import CQC.WeylTrace

/-! The three alphabets in the qutrit certificate, with distinct constant coefficients. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

inductive Letter
| T
| U
| V
deriving DecidableEq, Repr

open Letter

abbrev Slot : Letter → Type
  | T => Index
  | U => B
  | V => B

instance slotFintype (a : Letter) : Fintype (Slot a) := by
  cases a
  · exact inferInstanceAs (Fintype Index)
  · exact inferInstanceAs (Fintype B)
  · exact inferInstanceAs (Fintype B)

def address : ∀ a, Slot a → Index
  | T, j => j
  | U, j => (j,0)
  | V, j => (0,j)

def triple (P F G : Mat B) : Letter → Mat B
  | T => P
  | U => F
  | V => G

structure Coeffs where
  p : Index → ℂ
  f : B → ℂ
  g : B → ℂ

def Coeffs.get (w : Coeffs) : ∀ a, Slot a → ℂ
  | T, j => w.p j
  | U, j => w.f j
  | V, j => w.g j

def Coeffs.value (w : Coeffs) (t : List Letter) :=
  sumWords address w.get t (fun l => (doubleCos l : ℂ))

def Coeffs.symmetric (w : Coeffs) : Prop :=
  (∀ j, w.p (-j) = conj (w.p j)) ∧ (∀ j, w.f (-j) = conj (w.f j)) ∧
    (∀ j, w.g (-j) = conj (w.g j))

def Coeffs.represents (w : Coeffs) (P F G : Mat B) : Prop :=
  ∀ t : List Letter, 3*w.value t = 2*((trace (t.map (triple P F G)).prod).re : ℂ)

theorem resolves_hermitian {F : Mat B} {X : Frame B} {a : B → ℝ}
    (h : Resolves F X a) : F.IsHermitian := by
  apply coordinates_injective X
  rw [coords_star,show coordinates X F = diagR a from h]
  simp [diagR]

variable {X Y : Frame B} {P F G : Mat B} {a b : B → ℝ}

theorem expansion (hp : unbiased X Y) (ht : P.IsHermitian)
    (hu : Resolves F X a) (hv : Resolves G Y b) :
    ∃ (r : B) (w : Coeffs), r*r = 1 ∧ w.symmetric ∧ w.represents P F G ∧
      w.f = fourier 1 a ∧ w.g = fourier r b := by
  obtain ⟨r,h⟩ := choose_orientation hp
  let w : Coeffs := ⟨component X Y r P,fourier 1 a,fourier r b⟩
  refine ⟨r,w,h.sign,⟨h.real ht,fourier_neg _ _,fourier_neg _ _⟩,?_,rfl,rfl⟩
  have hm : ∀ u, (triple P F G u).IsHermitian := by
    rintro (_|_|_)
    · exact ht
    · exact resolves_hermitian hu
    · exact resolves_hermitian hv
  have hs : ∀ u, triple P F G u = ∑ i, w.get u i • mode X Y r (address u i) := by
    rintro (_|_|_)
    · exact h.expand hp P
    · exact first_axis hu Y r
    · exact second_axis hv X h.sign
  exact fun t => (h.trace_formula address w.get hp hm hs t).symm

end CQC.Cover.Weyl
end

/-! Invariance of every real trace word under the four independent sign choices. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open Letter

structure Signs where
  l : B
  r : B
  left : l*l = 1
  right : r*r = 1

namespace Signs
variable (s : Signs)

def flip (i : Index) : Index := (s.l*i.1,s.r*i.2)

theorem flip_twice (i : Index) : s.flip (s.flip i) = i := by
  simp only [flip,← mul_assoc,s.left,s.right,one_mul]

theorem flip_zero : s.flip 0 = 0 := by simp [flip]

theorem flip_zero_iff (i : Index) : s.flip i = 0 ↔ i = 0 := by
  constructor
  · intro h
    rw [← s.flip_twice i,h,s.flip_zero]
  · rintro rfl;exact s.flip_zero

theorem flip_sum (t : List Index) : (t.map s.flip).sum = s.flip t.sum := by
  induction t with
  | nil => simp [flip_zero]
  | cons i t ih =>
    simp only [List.map_cons,List.sum_cons,ih,flip,Prod.fst_add,Prod.snd_add,mul_add]
    rfl

theorem flip_power (i j : Index) :
    power (s.flip i) (s.flip j) = (s.l*s.r)*power i j := by
  simp only [power,flip]
  ring

theorem flip_winding (t : List Index) : winding (t.map s.flip) = (s.l*s.r)*winding t := by
  induction t with
  | nil => simp [winding]
  | cons i t ih =>
    rw [List.map_cons,winding,winding,ih,s.flip_sum,s.flip_power,mul_add]

theorem flip_weight (t : List Index) : doubleCos (t.map s.flip) = doubleCos t := by
  have hm (k : B) : s.l*s.r*k = 0 ↔ k = 0 := by
    have ha : s.l*s.r*(s.l*s.r) = 1 := by rw [mul_mul_mul_comm,s.left,s.right,one_mul]
    constructor
    · intro h
      rw [← one_mul k,← ha,mul_assoc (s.l*s.r),h,mul_zero]
    · rintro rfl;exact mul_zero _
  simp only [doubleCos,s.flip_sum,s.flip_zero_iff,s.flip_winding,hm]

def permute : ∀ a, Slot a → Slot a
  | T, j => s.flip j
  | U, j => s.l*j
  | V, j => s.r*j

theorem permute_twice (a : Letter) (j : Slot a) : s.permute a (s.permute a j) = j := by
  cases a with
  | T => exact s.flip_twice j
  | U =>
    change s.l*(s.l*(j:B)) = j
    rw [← mul_assoc,s.left,one_mul]
  | V =>
    change s.r*(s.r*(j:B)) = j
    rw [← mul_assoc,s.right,one_mul]

theorem permute_address (a : Letter) (j : Slot a) :
    address a (s.permute a j) = s.flip (address a j) := by
  cases a <;> simp [address,permute,flip]

def act (w : Coeffs) : Coeffs :=
  ⟨fun i => w.p (s.flip i),fun j => w.f (s.l*j),fun j => w.g (s.r*j)⟩

theorem permute_get (w : Coeffs) (a : Letter) (j : Slot a) :
    (s.act w).get a j = w.get a (s.permute a j) := by
  cases a <;> rfl

theorem act_words (w : Coeffs) (t : List Letter) (f : List Index → ℂ) :
    sumWords address (s.act w).get t (fun l => f (l.map s.flip)) =
      sumWords address w.get t f := by
  induction t generalizing f with
  | nil => rfl
  | cons a t ih =>
    rw [sumWords,sumWords]
    apply sum_bij' (fun j _ => s.permute a j) (fun j _ => s.permute a j)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun j _ => s.permute_twice a j)
      (fun j _ => s.permute_twice a j)
    intro j _
    simp only [s.permute_get,List.map_cons,s.permute_address]
    rw [ih (fun l => f (s.flip (address a j)::l))]

theorem act_value (w : Coeffs) (t : List Letter) : (s.act w).value t = w.value t := by
  simpa only [Coeffs.value,s.flip_weight] using s.act_words w t (fun l => (doubleCos l:ℂ))

end Signs

end CQC.Cover.Weyl
end

/-! Normalization and the two scalar quadratic factors. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open Letter

theorem tri_zero (i j : Index) : i+j = 0 ↔ j = -i := by
  rw [add_comm,eq_neg_iff_add_eq_zero]

theorem pair_cos (i j : Index) : doubleCos [i,j] = if j = -i then 2 else 0 := by
  by_cases e : j = -i
  · subst j
    have h : power i (-i) = 0 := by rw [power_swap,power_zero,neg_zero]
    simp [doubleCos,winding,h,power_zero,show power (-i) 0 = 0 by simp [power]]
  simp only [doubleCos,List.sum_cons,List.sum_nil,add_zero,tri_zero,if_neg e]

theorem tri_cos (i j k : Index) :
    doubleCos [i,j,k] = if i = -(j+k) then (if power j k = 0 then 2 else -1) else 0 := by
  by_cases e : i = -(j+k)
  · subst i
    simp only [doubleCos,winding,List.sum_cons,List.sum_nil,add_zero,power_zero,
      show power k 0 = 0 by simp [power],neg_add_cancel,if_true,zero_add]
  have hh : i+(j+k) ≠ 0 := mt eq_neg_iff_add_eq_zero.mpr e
  simp only [doubleCos,List.sum_cons,List.sum_nil,add_zero,if_neg e,if_neg hh]

theorem Coeffs.tt (w : Coeffs) : w.value [T,T] = 2 * ∑ i, w.p i * w.p (-i) := by
  change (∑ i : Index, w.p i * ∑ j : Index, w.p j * ((doubleCos [i,j] : ℤ):ℂ)) = _
  simp only [pair_cos,Int.cast_ite,Int.cast_ofNat,Int.cast_zero,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,if_true,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem Coeffs.uu (w : Coeffs) : w.value [U,U] = 2 * ∑ i, w.f i * w.f (-i) := by
  change (∑ i : B, w.f i * ∑ j : B, w.f j * ((doubleCos [(i,0),(j,0)] : ℤ):ℂ)) = _
  have h (i j : B) : ((j,0) : Index) = -(i,0) ↔ j = -i := by simp
  simp only [pair_cos,h,Int.cast_ite,Int.cast_ofNat,Int.cast_zero,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,if_true,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem Coeffs.unit_trace {w : Coeffs} {P F G : Mat B} (h : w.represents P F G)
    (ht : (trace (P*P)).re = 1) : (∑ i, w.p i * w.p (-i)) = (1/3:ℂ) := by
  have e := h [T,T]
  simp only [Coeffs.tt,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,triple,
    Matrix.mul_one,ht,Complex.ofReal_one] at e
  linear_combination (1/6:ℂ)*e

end CQC.Cover.Weyl
end

/-! Translations preserve trace polynomials and remove all products of nonzero total index on averaging. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open Letter

def frequency (u i : Index) : B := u.1*i.1 + u.2*i.2

theorem frequency_add (u i j : Index) :
    frequency u (i+j) = frequency u i + frequency u j := by
  simp only [frequency,Prod.fst_add,Prod.snd_add]
  ring

theorem frequency_neg (u i : Index) : frequency u (-i) = -frequency u i := by
  simp only [frequency,Prod.fst_neg,Prod.snd_neg]
  ring

def Coeffs.rotate (w : Coeffs) (u : Index) : Coeffs :=
  ⟨fun i => phase (frequency u i)*w.p i,
    fun j => phase (u.1*j)*w.f j,fun j => phase (u.2*j)*w.g j⟩

theorem Coeffs.get_rotate (w : Coeffs) (u : Index) (a : Letter) (i : Slot a) :
    (w.rotate u).get a i = phase (frequency u (address a i))*w.get a i := by
  cases a <;> simp only [rotate,get,address,frequency,mul_zero,zero_add,add_zero]

theorem Coeffs.rotate_words (w : Coeffs) (u : Index) (t : List Letter) (f : List Index → ℂ) :
    sumWords address (w.rotate u).get t f =
    sumWords address w.get t (fun l => phase (frequency u l.sum) * f l) := by
  induction t generalizing f with
  | nil => simp [sumWords,frequency]
  | cons a t ih =>
    rw [sumWords,sumWords]
    apply sum_congr rfl
    intro i _
    simp only [get_rotate,ih,List.sum_cons,frequency_add,phase_add,mul_assoc]
    rw [sumWords_scale address w.get t (phase (frequency u (address a i)))
      (fun l => phase (frequency u l.sum)*f (address a i::l))]
    ring

theorem Coeffs.rotate_value (w : Coeffs) (u : Index) (t : List Letter) :
    (w.rotate u).value t = w.value t := by
  rw [value,value,rotate_words]
  congr 1
  funext l
  by_cases e : l.sum = 0
  · simp [frequency,e]
  simp [doubleCos,e]

theorem Coeffs.rotate_symmetric {w : Coeffs} (h : w.symmetric) (u : Index) :
    (w.rotate u).symmetric := by
  simp only [symmetric,rotate,frequency_neg,phase_neg,mul_neg,h.1,h.2.1,h.2.2,map_mul,
    and_self,implies_true]

theorem Signs.act_symmetric (s : Signs) {w : Coeffs} (h : w.symmetric) :
    (s.act w).symmetric := by
  have e (j : Index) : s.flip (-j) = -s.flip j := by
    simp only [flip,Prod.fst_neg,Prod.snd_neg,mul_neg]
    rfl
  simp only [Coeffs.symmetric,act,e,mul_neg,h.1,h.2.1,h.2.2,and_self,implies_true]

theorem sum_phase (k : B) :
    ∑ i : B, phase (i*k) = if k = 0 then 3 else 0 := by
  by_cases e : k = 0
  · simp [e,B]
  simp_rw [mul_comm _ k]
  rw [phase_sum _ e,if_neg e]

theorem phase_average (i : Index) :
    ∑ u : Index, phase (frequency u i) = if i = 0 then 9 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [frequency,phase_add,← mul_sum,← sum_mul,sum_phase]
  obtain ⟨a,b⟩ := i
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha,hb]
  norm_num

end CQC.Cover.Weyl
end

/-! Cyclic evaluation of the spectral constraints, including their endpoints. -/

noncomputable section
namespace CQC.Cover.Weyl
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

def readout (f : B → ℂ) (t : B) := ∑ j, f j * phase (j*t)

def inside (l h : ℝ) (f : B → ℂ) : Prop :=
  ∀ t, ∃ v : ℝ, readout f t = (v:ℂ) ∧ l ≤ v ∧ v ≤ h

theorem fourier_inside {r : B} (hr : r*r = 1) {l h : ℝ} {a : B → ℝ}
    (hbound : ∀ i, l ≤ a i ∧ a i ≤ h) : inside l h (fourier r a) :=
  fun t => ⟨a (r*t),character_read hr _ t,hbound (r*t)⟩

theorem inside.flip {l h : ℝ} {f : B → ℂ} (hf : inside l h f) {r : B} (hr : r*r = 1) :
    inside l h (fun j => f (r*j)) := by
  intro t
  obtain ⟨v,e,b⟩ := hf (r*t)
  refine ⟨v,Eq.trans ?_ e,b⟩
  have g (j : B) : r*(r*j) = j := by rw [← mul_assoc,hr,one_mul]
  apply sum_bij' (fun j _ => r*j) (fun j _ => r*j) (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) (fun j _ => g j) (fun j _ => g j)
  intro j _
  rw [mul_mul_mul_comm r j r t,hr,one_mul]

theorem inside.shift {l h : ℝ} {f : B → ℂ} (hf : inside l h f) (b : B) :
    inside l h (fun j => phase (b*j)*f j) := by
  intro t
  obtain ⟨v,e,hv⟩ := hf (b+t)
  refine ⟨v,Eq.trans ?_ e,hv⟩
  apply sum_congr rfl
  intro j _
  rw [mul_add,phase_add,mul_comm j b]
  ring

def localizer (l h : ℝ) (f : B → ℂ) : ℂ :=
  ((∑ i, f i) - (l:ℂ)) * ((h:ℂ) - ∑ i, f i)

theorem inside.localize {l h : ℝ} {f : B → ℂ} (hf : inside l h f) :
    ∃ v : ℝ, 0 ≤ v ∧ localizer l h f = (v:ℂ) := by
  obtain ⟨v,e,lo,hi⟩ := hf 0
  simp only [readout,mul_zero,phase_zero,mul_one] at e
  exact ⟨(v-l)*(h-v),mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),
    by rw [localizer,e,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_sub]⟩

theorem translation_localizer (s : Signs) (u : Index) {l h : ℝ} {w : Coeffs}
    (hf : inside l h w.g) : ∃ v : ℝ, 0 ≤ v ∧
      localizer l h ((s.act w).rotate u).g = (v:ℂ) :=
  ((hf.flip s.right).shift u.2).localize

end CQC.Cover.Weyl
end
