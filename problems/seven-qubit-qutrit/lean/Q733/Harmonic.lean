import Q733.Pauli
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-! The seven-site Krawtchouk calculation for ordered pairs of distinct
sites, derived from the binary multiplication law. -/

namespace Q733.Binary
noncomputable section

open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 700000

def cell (p : Label) (i : Site) : ℕ :=
  if p.1 i = 0 ∧ p.2 i = 0 then 0 else 1

def wt (p : Label) : ℕ := ∑ i, cell p i

lemma bound (p : Label) : wt p ≤ 7 := by
  calc
    wt p ≤ ∑ _i : Site, 1 :=
      Finset.sum_le_sum (fun i _ => by unfold cell; split <;> decide)
    _ = 7 := by simp [Site]

lemma wt_zero (p : Label) : wt p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h1 (i : Site) : cell p i ≤ wt p :=
      single_le_sum (f := cell p) (fun _ _ => Nat.zero_le _) (mem_univ _)
    have h2 (i : Site) : p.1 i = 0 ∧ p.2 i = 0 := by
      have e := Nat.eq_zero_of_le_zero ((h1 i).trans h.le)
      unfold cell at e
      split at e
      · assumption
      · contradiction
    exact Prod.ext (funext fun i => (h2 i).1) (funext fun i => (h2 i).2)
  · rintro rfl
    simp [wt, cell]

def axes (a : Fin 3) : Bit × Bit :=
  if a=0 then (1,0) else if a=1 then (0,1) else (1,1)
def atSite (i : Site) (a : Fin 3) : Label :=
  (Pi.single i (axes a).1,Pi.single i (axes a).2)

lemma not_zero : ∀ a, ¬ ((axes a).1 = 0 ∧ (axes a).2 = 0) := by decide +kernel

lemma wt_pair {i j : Site} (h : i≠j) (a b : Fin 3) :
    wt (atSite i a + atSite j b) = 2 := by
  have e (k : Site) : cell (atSite i a + atSite j b) k =
      (if k=i then 1 else 0) + (if k=j then 1 else 0) := by
    by_cases hi : k=i
    · subst k
      simp [cell,atSite,h,Ne.symm h,Pi.single_apply,not_zero]
    by_cases hj : k=j
    · subst k
      simp [cell,atSite,h,Ne.symm h,Pi.single_apply,not_zero]
    simp [cell,atSite,Pi.single_apply,hi,hj]
  simp only [wt,e,Finset.sum_add_distrib]
  simp

lemma comm_sum (a b p : Label) :
    comm (a+b) p = comm a p * comm b p := by
  simp only [comm, Prod.fst_add, Prod.snd_add, char_add, char_add']
  ring

lemma local_sum (p : Label) (i : Site) :
    ∑ a, comm (atSite i a) p = 3-4*(cell p i : ℂ) := by
  have e (a : Fin 3) : comm (atSite i a) p =
      sign ((axes a).2*p.1 i) * sign ((axes a).1*p.2 i) := by
    unfold comm atSite
    rw [char_swap p.2,char_single,char_single]
  rw [Fin.sum_univ_three, e, e, e]
  have h (x : Bit) : x = 0 ∨ x = 1 := or_iff_not_imp_left.mpr (one_bit x)
  rcases h (p.1 i) with hi|hi <;> rcases h (p.2 i) with hj|hj <;>
    norm_num [axes,cell,hi,hj,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

def aggregate (p : Label) : ℂ :=
  ∑ i : Site, ∑ j : Site, if i=j then 0 else
    ∑ a, ∑ b, comm (atSite i a + atSite j b) p

lemma aggregate_eval (p : Label) :
    aggregate p = (21-4*(wt p:ℂ))^2 - (63-8*(wt p:ℂ)) := by
  let f (i : Site) : ℂ := 3-4*(cell p i:ℂ)
  have hh (i j : Site) :
      (∑ a, ∑ b, comm (atSite i a + atSite j b) p) = f i*f j := by
    simp only [comm_sum, ← Finset.mul_sum, ← Finset.sum_mul, local_sum, f]
  have pair (i j : Site) :
      (if i=j then (0:ℂ) else f i*f j) =
        f i*f j - if i=j then f i*f i else 0 := by
    by_cases h : i=j <;> simp [h]
  have sq (i : Site) : f i*f i = 9 - 8*(cell p i:ℂ) := by
    unfold f cell
    split <;> norm_num
  have s : ∑ i, f i = 21-4*(wt p:ℂ) := by
    simp [f,Finset.sum_sub_distrib, ← Finset.mul_sum,wt,Site]
    ring
  have ss : ∑ i, f i*f i = 63-8*(wt p:ℂ) := by
    simp [sq,Finset.sum_sub_distrib, ← Finset.mul_sum,wt,Site]
    ring
  unfold aggregate
  simp only [hh,pair,Finset.sum_sub_distrib,Finset.sum_ite_eq,mem_univ,if_true,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [s,ss,pow_two]

def omega : Label := (1,1)
def reflect (A : Op) : Op := W omega * Aᵀ * (W omega)ᴴ

lemma nat_sign (n : ℕ) : sign (n:Bit) = (-1:ℂ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, sign_sum, sign_one, ih, pow_succ]

lemma parity (p : Label) :
    char p.2 p.1 * comm omega p = (-1:ℂ)^wt p := by
  have h : ∀ a b : Bit, a*b+(1*b+a*1) =
      if b = 0 ∧ a = 0 then 0 else 1 := by decide +kernel
  have e (i : Site) : p.2 i*p.1 i + (1*p.1 i + p.2 i*1) = (cell p i:Bit) := by
    rw [h]
    simp [cell]
  unfold comm omega char
  simp only [Pi.one_apply, ← sign_sum, ← Finset.sum_add_distrib, e]
  rw [← Nat.cast_sum, ← wt, nat_sign]

lemma reflect_W (p : Label) : reflect (W p) = (-1:ℂ)^wt p • W p := by
  rw [reflect,trans,Matrix.mul_smul,Matrix.smul_mul,conjugate,smul_smul,parity]

def eigen (p : Label) : ℂ := (1+(-1:ℂ)^wt p)*(6+aggregate p)

theorem eigen_eval (p : Label) :
    eigen p = if p = 0 then 768 else if wt p = 2 then 256 else 0 := by
  simp only [eigen,aggregate_eval, ← wt_zero p]
  have hb := bound p
  generalize wt p = n at *
  interval_cases n <;> norm_num

end
end Q733.Binary
