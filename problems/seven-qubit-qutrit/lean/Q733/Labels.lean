import Q733.Transfer

/-! Injective enumeration of the one- and two-site Pauli labels. -/

namespace Q733.Binary
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 1500000

abbrev Atom := Site × Fin 3
abbrev Two := (Site × Site) × (Fin 3 × Fin 3)

def first (u : Atom) := atSite u.1 u.2
def second (u : Two) := atSite u.1.1 u.2.1 + atSite u.1.2 u.2.2

def symbols : Finset Label := univ.image first
def ordered : Finset Two := univ.filter fun u => u.1.1 < u.1.2
def doubles : Finset Label := ordered.image second

lemma read_site (i : Site) (a : Fin 3) :
    ((atSite i a).1 i,(atSite i a).2 i) = axes a := by simp [atSite]

lemma axes_inj : ∀ a b, axes a = axes b → a=b := by decide +kernel

lemma cell_one (i k : Site) (a : Fin 3) :
    cell (atSite i a) k = if k=i then 1 else 0 := by
  by_cases h : k=i
  · subst k
    simp [cell,atSite,not_zero]
  simp [cell,atSite,Pi.single_apply,h]

lemma wt_first (u : Atom) : wt (first u) = 1 := by
  simp [wt, first, cell_one]

lemma symbols_wt {p : Label} (h : p ∈ symbols) : wt p = 1 := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  exact wt_first u

lemma doubles_wt {p : Label} (h : p ∈ doubles) : wt p = 2 := by
  obtain ⟨⟨⟨i,j⟩,a,b⟩,q,rfl⟩ := mem_image.mp h
  have e : i<j := (mem_filter.mp q).2
  exact wt_pair e.ne a b

lemma inj_first : Function.Injective first := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change atSite i a = atSite j b at h
  have t := congrArg (fun z => cell z i) h
  simp only [cell_one, if_pos rfl] at t
  by_cases eq : i=j
  · subst j
    have s := congrArg (fun z : Label => (z.1 i,z.2 i)) h
    have z : axes a = axes b := (read_site i a).symm.trans (s.trans (read_site i b))
    rw [axes_inj _ _ z]
  simp [eq] at t

lemma read_left {i j : Site} (h : i ≠ j) (a b : Fin 3) :
    ((atSite i a + atSite j b).1 i,(atSite i a + atSite j b).2 i) = axes a := by
  simp [atSite,Pi.single_apply,h,Ne.symm h]

lemma pair_cell {i j : Site} (h : i ≠ j) (a b : Fin 3) (k : Site) :
    cell (atSite i a + atSite j b) k = 1 ↔ k=i ∨ k=j := by
  by_cases h1 : k=i
  · subst k
    simp [cell,atSite,Pi.single_apply,h,Ne.symm h,not_zero]
  by_cases h2 : k=j
  · subst k
    simp [cell,atSite,Pi.single_apply,h,Ne.symm h,not_zero]
  simp [cell,atSite,Pi.single_apply,h1,h2]

lemma inj_second : Set.InjOn second ↑ordered := by
  rintro ⟨⟨i,j⟩,a,b⟩ h ⟨⟨l,r⟩,c,d⟩ t e
  have hij : i<j := (mem_filter.mp h).2
  have hlr : l<r := (mem_filter.mp t).2
  change atSite i a + atSite j b = atSite l c + atSite r d at e
  have site (s : Site) : (s=i ∨ s=j) ↔ (s=l ∨ s=r) := by
    rw [← pair_cell hij.ne a b,← pair_cell hlr.ne c d,e]
  have xil := (site i).mp (Or.inl rfl)
  have xjl := (site j).mp (Or.inr rfl)
  have jr : j ≤ r := xjl.elim (fun v => le_trans v.le hlr.le) (fun v => v.le)
  have el : i=l := xil.resolve_right (lt_of_lt_of_le hij jr).ne
  have er : j=r := xjl.resolve_left (by rw [← el]; exact hij.ne.symm)
  subst l
  subst r
  have ha := congrArg (fun z : Label => (z.1 i,z.2 i)) e
  have za : axes a = axes c :=
    (read_left hij.ne a b).symm.trans (ha.trans (read_left hij.ne c d))
  rw [add_comm (atSite i a),add_comm (atSite i c)] at e
  have hb := congrArg (fun z : Label => (z.1 j,z.2 j)) e
  have zb : axes b = axes d :=
    (read_left hij.ne.symm b a).symm.trans (hb.trans (read_left hij.ne.symm d c))
  rw [axes_inj _ _ za,axes_inj _ _ zb]

end
end Q733.Binary
