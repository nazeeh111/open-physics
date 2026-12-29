import CQC.OrbitMoment
import CQC.OrbitSharp

/-! Two sharp, uniform statements. The same nonnegative coefficient is
least for either task over finite qubit measurements with parameter d.
The upper bounds also hold for finite alphabets in larger universes. -/
noncomputable section
namespace CQC.Orbit
open Matrix Finset CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 3200000

def InformationConstants (d : ℝ) : Set ℝ := {c | 0 ≤ c ∧
  ∀ {I J : Type} [Fintype I] [Fintype J] (M : I → Mat (Fin 2)) (T : J → Mat (Fin 2)) (p : J → ℝ),
  (∀ i, (M i).PosSemidef) → (∑ i, M i = 1) → parameter M = d →
  (∀ j, (T j).PosSemidef) → (∀ j, trace (T j) = 1) →
  (∀ j, 0 ≤ p j) → (∑ j, p j = 1) →
  mutualBits (fun j i => p j * (trace (M i * T j)).re) ≤
    c * (vonNeumann (∑ j, p j • T j) - ∑ j, p j * vonNeumann (T j))}

def RelativeConstants (d : ℝ) : Set ℝ := {c | 0 ≤ c ∧
  ∀ {I : Type} [Fintype I] (T : I → Mat (Fin 2)) (M N : Mat (Fin 2))
    (U : Frame (Fin 2)) (l : Fin 2 → ℝ),
  (∀ i, (T i).PosSemidef) → (∑ i, T i = 1) → parameter T = d →
  M.PosSemidef → trace M = 1 → N.PosSemidef → trace N = 1 → Resolves N U l →
  (∀ i, 0 ≤ l i) → (∀ i, l i = 0 → observed U M i = 0) →
  classicalD (fun i => (trace (T i * M)).re) (fun i => (trace (T i * N)).re) / Real.log 2 ≤
    c * relativeBits M U l}

theorem exact_parameter {I : Type*} [Fintype I] {M : I → Mat (Fin 2)} {d : ℝ}
    (he : ∀ i, (M i).PosSemidef) (hc : ∑ i, M i = 1) (hd : 0 ≤ d)
    (h : MomentBound M d) (hmin : ∀ e, MomentBound M e → d ≤ e) :
    parameter M = d := by
  have a := (least_parameter he hc).1
  exact le_antisymm (a.2 ⟨hd,h⟩) (hmin _ a.1.2)

theorem optimal_information {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) :
    IsLeast (InformationConstants d) (2*d/(1+d)) := by
  refine ⟨⟨by positivity,?_⟩,?_⟩
  · intro I J _ _ M T p he hc h hs hn hp ht
    rw [← h]
    exact information_rate he hc hp ht hs hn
  intro c h
  rcases hd.eq_or_lt with e|e
  · subst d
    simpa using (show 0 ≤ c from h.1)
  by_contra! k
  obtain ⟨M,T,p,he,hc,hb,hl,hs,hn,hp,ht,hlt⟩ := information_sharp e hu k
  exact (not_lt_of_ge (h.2 M T p he hc (exact_parameter he hc hd hb hl) hs hn hp ht)) hlt

theorem optimal_relative {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) :
    IsLeast (RelativeConstants d) (2*d/(1+d)) := by
  refine ⟨⟨by positivity,?_⟩,?_⟩
  · intro I _ T M N U l he hc h hm ht hn hs hf hl hi
    rw [← h]
    exact relative_rate he hc hm ht hn hs hf hl hi
  intro c h
  rcases hd.eq_or_lt with e|e
  · subst d
    simpa using (show 0 ≤ c from h.1)
  by_contra! k
  obtain ⟨T,M,N,U,l,he,hc,hb,hl,hm,ht,hn,hs,hf,hp,hlt⟩ := relative_sharp e hu h.1 k
  have hv := h.2 T M N U l he hc (exact_parameter he hc hd hb hl) hm ht hn hs hf
    (fun i => (hp i).le) (fun i hi => False.elim ((hp i).ne' hi))
  exact (not_lt_of_ge hv) hlt

end CQC.Orbit
#print axioms CQC.Orbit.exact_parameter
#print axioms CQC.Orbit.optimal_information
#print axioms CQC.Orbit.optimal_relative
