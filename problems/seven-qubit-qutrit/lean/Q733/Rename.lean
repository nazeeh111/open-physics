import Q733.Bound

/-! Covariance under site permutations, at the level of individual columns. -/
namespace Q733.Binary
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 450000

def Attain (e : Label) := ∃ V : Frame 4, Vᴴ*V = 1 ∧ Almost V e

lemma cut_entry {k : ℕ} (V : Frame k) (p : Label) (i j : Fin k) :
    cut V (W p) i j =
    ∑ x, star (V (x+p.1) i) * char p.2 x * V x j := by
  simp only [cut,Matrix.mul_apply,Matrix.conjTranspose_apply,entry,mul_ite,mul_zero,
    Finset.sum_ite_eq',mem_univ,if_true]

def permKet (e : Equiv.Perm Site) : Equiv.Perm Ket where
  toFun x j := x (e j)
  invFun x j := x (e.symm j)
  left_inv _ := by funext j; simp
  right_inv _ := by funext j; simp

def permLabel (e : Equiv.Perm Site) (p : Label) : Label :=
  (permKet e p.1,permKet e p.2)

def permFrame {k : ℕ} (e : Equiv.Perm Site) (V : Frame k) : Frame k :=
  Matrix.of fun x i => V (permKet e x) i

variable (e : Equiv.Perm Site)

lemma permutation_add (p q : Label) :
    permLabel e (p+q) = permLabel e p + permLabel e q := rfl

lemma permutation_weight (p : Label) : wt (permLabel e p) = wt p :=
  Equiv.sum_comp e (cell p)

lemma permutation_inj : Function.Injective (permLabel e) := by
  intro p q h
  exact Prod.ext ((permKet e).injective (congrArg Prod.fst h))
    ((permKet e).injective (congrArg Prod.snd h))

lemma permutation_site (i j : Site) (a : Fin 3) (h : e i = j) :
    permLabel e (atSite j a) = atSite i a := by
  subst j
  have cell_eq (x : Bit) : permKet e (Pi.single (e i) x) = Pi.single i x := by
    funext k
    change (Pi.single (e i) x : Ket) (e k) = _
    simp [Pi.single_apply]
  exact Prod.ext (cell_eq _) (cell_eq _)

lemma permutation_char (x y : Ket) : char (permKet e x) (permKet e y) = char x y :=
  congrArg sign (Equiv.sum_comp e (fun i => x i * y i))

lemma permutation_cut {k : ℕ} (V : Frame k) (p : Label) :
    cut (permFrame e V) (W p) = cut V (W (permLabel e p)) := by
  ext i j
  rw [cut_entry,cut_entry]
  have h : ∀ x y, permKet e (x+y) = permKet e x + permKet e y := fun _ _ => rfl
  refine Eq.trans ?_ (Equiv.sum_comp (permKet e)
    (fun x => star (V (x+(permLabel e p).1) i) * char (permLabel e p).2 x * V x j))
  simp only [permFrame,Matrix.of_apply,h,permLabel,permutation_char]

theorem permutation_attain {old new : Label} (h : permLabel e new = old)
    (w : Attain old) : Attain new := by
  obtain ⟨V,hV,hw⟩ := w
  refine ⟨permFrame e V,?_,?_⟩
  · have t := permutation_cut e V 0
    have z : permLabel e 0 = 0 := rfl
    simpa only [z,W_zero,cut,Matrix.mul_one,hV] using t
  · intro p hl hu he
    have noteq : permLabel e p ≠ old := fun ht =>
      he (permutation_inj e (ht.trans h.symm))
    obtain ⟨c,hc⟩ := hw (permLabel e p) (by rw [permutation_weight]; exact hl)
       (by rw [permutation_weight]; exact hu) noteq
    exact ⟨c,(permutation_cut e V p).trans hc⟩

lemma perm_two {a b i j : Site} (hab : a≠b) (hij : i≠j) :
    ∃ f : Equiv.Perm Site, f a = i ∧ f b = j := by
  let g := Equiv.swap a i
  have ha : g a = i := Equiv.swap_apply_left a i
  have hb : g b ≠ i := fun h => hab (g.injective (ha.trans h.symm))
  refine ⟨g.trans (Equiv.swap (g b) j),?_,?_⟩
  · rw [Equiv.trans_apply,ha]
    exact Equiv.swap_apply_of_ne_of_ne hb.symm hij
  · exact Equiv.swap_apply_left _ _

end
end Q733.Binary
