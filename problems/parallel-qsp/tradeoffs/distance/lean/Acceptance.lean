import Calibration
import Consequences

/-!
# Independent statements for the sorting formula

The principal statements use direct interval suprema and costs of
explicit complex products. The common-cap test unfolds the occurrence
and capacity conditions as well.
-/

noncomputable section
namespace Ordinary

def checkHeight (a : Row ℂ ℂ) : ℝ :=
  sSup ((fun x : ℝ =>
    ‖((a.markers ++ a.items).map (fun z => ((x : ℂ)-z)/(1-z))).prod‖)
        '' Set.Icc (-1:ℝ) 1)

theorem check_common {s : ℝ} {ms xs : List ℂ} {k q : ℕ}
    (h : 6 ≤ s) (hm : ∀ z ∈ ms, ‖(-1:ℂ)-z‖ ≤ 1/(8*s))
    (hx : ∀ z ∈ xs, 0 ≤ z.re ∧ z.re ≤ 1/2 ∧ |z.im| ≤ 1 ∧
      ‖(-1:ℂ)-z‖ / ‖1-z‖ ≤ s ^ (1/(s-1)))
    (he : ((ms.length + xs.length : ℕ) : ℝ) = ms.length * s)
    (hs : xs.Pairwise (fun z w => ‖(-1:ℂ)-z‖ / ‖1-z‖ ≤ ‖(-1:ℂ)-w‖ / ‖1-w‖))
    (hk : ms.length ≤ k) (ht : ms.length + xs.length ≤ k*q) :
    IsLeast {t : ℝ | ∃ rs : List (Row ℂ ℂ),
      (List.Forall₂ (fun c a => a.markers.length + a.items.length ≤ c)
        (List.replicate k q) rs ∧
        (rs.flatMap Row.markers).Perm ms ∧ (rs.flatMap Row.items).Perm xs) ∧
      t = (rs.map checkHeight).prod / checkHeight ⟨ms,xs⟩}
      (((xs.take (ms.length + xs.length - ms.length*q)).map
        (fun z => ‖(-1:ℂ)-z‖ / ‖1-z‖)).prod) :=
  common_cost h hm hx he hs hk ht

theorem check_unequal {s : ℝ} {ms xs : List ℂ} {cs : List ℕ}
    (h : 6 ≤ s) (hm : ∀ z ∈ ms, Marker s z) (hx : ∀ z ∈ xs, Regular s z)
    (he : ((ms.length + xs.length : ℕ) : ℝ) = ms.length * s)
    (hs : xs.Pairwise (fun z w => weight z ≤ weight w))
    (ho : cs.Pairwise (· ≥ ·)) (hc : ∀ c ∈ cs, c ≤ ⌈s⌉₊)
    (ht : ms.length + xs.length ≤ cs.sum) :
    IsLeast {t : ℝ | ∃ rs, Fits cs ms xs rs ∧ t =
        (rs.map checkHeight).prod / checkHeight ⟨ms,xs⟩}
      (((xs.take (ms.length + xs.length - (cs.take ms.length).sum)).map weight).prod) :=
  sorted_cost h hm hx he hs ho hc ht

theorem check_calibration {s β b : ℝ} (h : 6 ≤ s) (hb : |b| ≤ 1)
    (lo : 1 ≤ β) (hi : β ≤ s ^ (1/(s-1))) :
    ∃! a : ℝ, Regular s ⟨a,b⟩ ∧ ‖(-1:ℂ)-⟨a,b⟩‖ / ‖(1:ℂ)-⟨a,b⟩‖ = β :=
  calibrate h hb lo hi

/-- Nondegenerate sorting example with strictly unequal weights. -/
theorem check_order :
    IsLeast {t : ℝ | ∃ rs, Fits [3,2,1] [true]
      ([2,3,5,7,11] : List ℝ) rs ∧ t =
        mass (fun a : Row Bool ℝ => mass id a.pays) rs} 30 := by
  have h := allocation_minimum (caps := [3,2,1]) (ms := [true])
    (xs := ([2,3,5,7,11] : List ℝ)) (w := id)
    (by norm_num [List.pairwise_cons]) (by norm_num)
    (by norm_num [List.pairwise_cons]) (by norm_num)
  norm_num [mass, gap] at h ⊢
  exact h

end Ordinary
