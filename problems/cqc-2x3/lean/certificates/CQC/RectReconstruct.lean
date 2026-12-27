import CQC.RectMultipliers
import CQC.RectSlotSum

set_option maxHeartbeats 80000000
set_option maxRecDepth 32000

noncomputable section
namespace CQC.Cover.Weyl.Rectangle.Scheme
open CQC.Cover.Packed CQC.Cover.Boxes

open CQC.Cover.Weyl.Rectangle.Library

/- Project an individual slot before joining the slots. The proof
of each projection holds for an arbitrary suffix and therefore
composes without reducing an append of long lists in a proof. -/
private structure Extract where
  entries : InstanceList
  patterns : List Pattern → List Pattern
  amounts : List ℤ → List ℤ
  patterns_eq (t : List Pattern) : entries.map Prod.fst ++ t = patterns t
  amounts_eq (t : List ℤ) : entries.map Prod.snd ++ t = amounts t

private def link (p q : Extract) : Extract where
  entries := p.entries ++ q.entries
  patterns := fun t => p.patterns (q.patterns t)
  amounts := fun t => p.amounts (q.amounts t)
  patterns_eq t := by
    rw [List.map_append,List.append_assoc,q.patterns_eq,p.patterns_eq]
  amounts_eq t := by
    rw [List.map_append,List.append_assoc,q.amounts_eq,p.amounts_eq]

private theorem extract_patterns (k : Extract) :
    descriptors k.entries = (k.patterns []).map Pattern.packed := by
  have h := k.patterns_eq []
  rw [List.append_nil] at h
  rw [← h,List.map_map]
  rfl

private theorem extract_amounts (k : Extract) :
    k.entries.map Prod.snd = k.amounts [] := by
  have h := k.amounts_eq []
  rw [List.append_nil] at h
  exact h

private def read_n00 (m : ℤ) : Extract where
  entries := n00 m
  patterns := fun rest => PTUU.term :: rest
  amounts := fun rest => m*(96) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_n11 (m : ℤ) : Extract where
  entries := n11 m
  patterns := fun rest => PTVV.term :: rest
  amounts := fun rest => m*(96) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_n01 (m : ℤ) : Extract where
  entries := n01 m
  patterns := fun rest => PTUV.term :: PTVU.term :: rest
  amounts := fun rest => m*(96) :: m*(96) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_n02 (m : ℤ) : Extract where
  entries := n02 m
  patterns := fun rest => PTUUU.term :: rest
  amounts := fun rest => m*(192) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_n13 (m : ℤ) : Extract where
  entries := n13 m
  patterns := fun rest => PTVVV.term :: rest
  amounts := fun rest => m*(192) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_n22 (m : ℤ) : Extract where
  entries := n22 m
  patterns := fun rest => PTUUUU.term :: rest
  amounts := fun rest => m*(96) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_n33 (m : ℤ) : Extract where
  entries := n33 m
  patterns := fun rest => PTVVVV.term :: rest
  amounts := fun rest => m*(96) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_n04 (m : ℤ) : Extract where
  entries := n04 m
  patterns := fun rest => PTUUV.term :: PTUVU.term :: PTVUU.term :: rest
  amounts := fun rest => m*(48) :: m*(96) :: m*(48) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_n14 (m : ℤ) : Extract where
  entries := n14 m
  patterns := fun rest => PTVUV.term :: PTUVV.term :: PTVVU.term :: rest
  amounts := fun rest => m*(96) :: m*(48) :: m*(48) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_n44 (m : ℤ) : Extract where
  entries := n44 m
  patterns := fun rest => PTUVUV.term :: PTUVVU.term :: PTVUUV.term :: PTVUVU.term :: rest
  amounts := fun rest => m*(24) :: m*(24) :: m*(24) :: m*(24) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d00 (m : ℤ) : Extract where
  entries := d00 m
  patterns := fun rest => PTUU.term :: PUTU.term :: rest
  amounts := fun rest => m*(-32) :: m*(-64) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d01 (m : ℤ) : Extract where
  entries := d01 m
  patterns := fun rest => PTUV.term :: PUTV.term :: PTVU.term :: PVTU.term :: rest
  amounts := fun rest => m*(-32) :: m*(-64) :: m*(-32) :: m*(-64) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d02 (m : ℤ) : Extract where
  entries := d02 m
  patterns := fun rest => PTUUU.term :: PUTUU.term :: PUUTU.term :: rest
  amounts := fun rest => m*(-64) :: m*(-64) :: m*(-64) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d03 (m : ℤ) : Extract where
  entries := d03 m
  patterns := fun rest => PTUVV.term :: PUTVV.term :: PTVVU.term :: PVVTU.term :: rest
  amounts := fun rest => m*(-32) :: m*(-64) :: m*(-32) :: m*(-64) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d04 (m : ℤ) : Extract where
  entries := d04 m
  patterns := fun rest => PTUUV.term :: PUTUV.term :: PTUVU.term :: PUVTU.term :: PUTVU.term :: PTVUU.term :: PVUTU.term :: rest
  amounts := fun rest => m*(-16) :: m*(-32) :: m*(-32) :: m*(-32) :: m*(-32) :: m*(-16) :: m*(-32) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d11 (m : ℤ) : Extract where
  entries := d11 m
  patterns := fun rest => PTVV.term :: PVTV.term :: rest
  amounts := fun rest => m*(-32) :: m*(-64) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d12 (m : ℤ) : Extract where
  entries := d12 m
  patterns := fun rest => PTVUU.term :: PVTUU.term :: PTUUV.term :: PUUTV.term :: rest
  amounts := fun rest => m*(-32) :: m*(-64) :: m*(-32) :: m*(-64) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d13 (m : ℤ) : Extract where
  entries := d13 m
  patterns := fun rest => PTVVV.term :: PVTVV.term :: PVVTV.term :: rest
  amounts := fun rest => m*(-64) :: m*(-64) :: m*(-64) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d14 (m : ℤ) : Extract where
  entries := d14 m
  patterns := fun rest => PTVUV.term :: PVTUV.term :: PTUVV.term :: PUVTV.term :: PTVVU.term :: PVTVU.term :: PVUTV.term :: rest
  amounts := fun rest => m*(-32) :: m*(-32) :: m*(-16) :: m*(-32) :: m*(-16) :: m*(-32) :: m*(-32) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d22 (m : ℤ) : Extract where
  entries := d22 m
  patterns := fun rest => PTUUUU.term :: PUUTUU.term :: rest
  amounts := fun rest => m*(-32) :: m*(-64) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d23 (m : ℤ) : Extract where
  entries := d23 m
  patterns := fun rest => PTUUVV.term :: PUUTVV.term :: PTVVUU.term :: PVVTUU.term :: rest
  amounts := fun rest => m*(-32) :: m*(-64) :: m*(-32) :: m*(-64) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d24 (m : ℤ) : Extract where
  entries := d24 m
  patterns := fun rest => PTUUUV.term :: PUUTUV.term :: PTUVUU.term :: PUVTUU.term :: PTUUVU.term :: PUUTVU.term :: PTVUUU.term :: PVUTUU.term :: rest
  amounts := fun rest => m*(-16) :: m*(-32) :: m*(-16) :: m*(-32) :: m*(-16) :: m*(-32) :: m*(-16) :: m*(-32) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d33 (m : ℤ) : Extract where
  entries := d33 m
  patterns := fun rest => PTVVVV.term :: PVVTVV.term :: rest
  amounts := fun rest => m*(-32) :: m*(-64) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d34 (m : ℤ) : Extract where
  entries := d34 m
  patterns := fun rest => PTVVUV.term :: PVVTUV.term :: PTUVVV.term :: PUVTVV.term :: PTVVVU.term :: PVVTVU.term :: PTVUVV.term :: PVUTVV.term :: rest
  amounts := fun rest => m*(-16) :: m*(-32) :: m*(-16) :: m*(-32) :: m*(-16) :: m*(-32) :: m*(-16) :: m*(-32) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d44 (m : ℤ) : Extract where
  entries := d44 m
  patterns := fun rest => PTUVUV.term :: PUVTUV.term :: PTUVVU.term :: PUVTVU.term :: PTVUUV.term :: PVUTUV.term :: PTVUVU.term :: PVUTVU.term :: rest
  amounts := fun rest => m*(-8) :: m*(-16) :: m*(-8) :: m*(-16) :: m*(-8) :: m*(-16) :: m*(-8) :: m*(-16) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d05 (m : ℤ) : Extract where
  entries := d05 m
  patterns := fun rest => PTUUUV.term :: PUTUUV.term :: PTUUVU.term :: PUUVTU.term :: PUTUVU.term :: PTUVUU.term :: PUVUTU.term :: PUTVUU.term :: PTVUUU.term :: PVUUTU.term :: rest
  amounts := fun rest => m*(-8) :: m*(-16) :: m*(-24) :: m*(-16) :: m*(-32) :: m*(-24) :: m*(-32) :: m*(-16) :: m*(-8) :: m*(-16) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d06 (m : ℤ) : Extract where
  entries := d06 m
  patterns := fun rest => PTUVUV.term :: PUTVUV.term :: PTVUVU.term :: PVUVTU.term :: PTUUVV.term :: PUTUVV.term :: PTUVVU.term :: PUVVTU.term :: PUTVVU.term :: PTVVUU.term :: PVVUTU.term :: rest
  amounts := fun rest => m*(-16) :: m*(-32) :: m*(-16) :: m*(-32) :: m*(-8) :: m*(-16) :: m*(-16) :: m*(-16) :: m*(-16) :: m*(-8) :: m*(-16) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d15 (m : ℤ) : Extract where
  entries := d15 m
  patterns := fun rest => PTVUUV.term :: PVTUUV.term :: PTUUVV.term :: PUUVTV.term :: PTVUVU.term :: PVTUVU.term :: PTUVUV.term :: PUVUTV.term :: PTVVUU.term :: PVTVUU.term :: PVUUTV.term :: rest
  amounts := fun rest => m*(-16) :: m*(-16) :: m*(-8) :: m*(-16) :: m*(-16) :: m*(-32) :: m*(-16) :: m*(-32) :: m*(-8) :: m*(-16) :: m*(-16) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_d16 (m : ℤ) : Extract where
  entries := d16 m
  patterns := fun rest => PTVVUV.term :: PVTVUV.term :: PTVUVV.term :: PVUVTV.term :: PVTUVV.term :: PTUVVV.term :: PUVVTV.term :: PTVVVU.term :: PVTVVU.term :: PVVUTV.term :: rest
  amounts := fun rest => m*(-24) :: m*(-32) :: m*(-24) :: m*(-32) :: m*(-16) :: m*(-8) :: m*(-16) :: m*(-8) :: m*(-16) :: m*(-16) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_s00 (m : ℤ) : Extract where
  entries := s00 m
  patterns := fun rest => PTVVaux.term :: PVTVaux.term :: rest
  amounts := fun rest => m*(96) :: m*(-96) :: rest
  patterns_eq _ := rfl
  amounts_eq _ := rfl

private def read_n (n : Fixed.Entries) : Extract :=
  (link (link (link (link (link (link (link (link (link (read_n00 (n 0 0))
    (read_n11 (n 1 1)))
    (read_n01 (n 0 1)))
    (read_n02 (n 0 2)))
    (read_n13 (n 1 3)))
    (read_n22 (n 2 2)))
    (read_n33 (n 3 3)))
    (read_n04 (n 0 4)))
    (read_n14 (n 1 4)))
    (read_n44 (n 4 4)))

private def read_d (d : Fixed.Entries) : Extract :=
  (link (link (link (link (link (link (link (link (link (link (link (link (link (link (link (link (link (link (read_d00 (d 0 0))
    (read_d01 (d 0 1)))
    (read_d02 (d 0 2)))
    (read_d03 (d 0 3)))
    (read_d04 (d 0 4)))
    (read_d11 (d 1 1)))
    (read_d12 (d 1 2)))
    (read_d13 (d 1 3)))
    (read_d14 (d 1 4)))
    (read_d22 (d 2 2)))
    (read_d23 (d 2 3)))
    (read_d24 (d 2 4)))
    (read_d33 (d 3 3)))
    (read_d34 (d 3 4)))
    (read_d44 (d 4 4)))
    (read_d05 (d 0 5)))
    (read_d06 (d 0 6)))
    (read_d15 (d 1 5)))
    (read_d16 (d 1 6)))

private def read_s (s : ℤ) : Extract :=
  (read_s00 s)

private def readAll (n d : Fixed.Entries) (s : ℤ) : Extract :=
  link (link (read_n n) (read_d d)) (read_s s)

private theorem select_eq (n d : Fixed.Entries) (s : ℤ) :
    select n d s = (readAll n d s).entries := by
  rfl

def zeroTable : Fixed.Entries := fun _ _ => 0

private def templates := (readAll zeroTable zeroTable 0).patterns []

private theorem coefficients (n d : Fixed.Entries) (s : ℤ) :
    (readAll n d s).amounts [] = multipliers n d s := by
  rfl

private theorem patterns_eq (n d : Fixed.Entries) (s : ℤ) :
    (readAll n d s).patterns [] = templates := by
  rfl

private theorem table_ok : templates.map Pattern.packed = bank := by
  decide +kernel

theorem bank_read : descriptors (select zeroTable zeroTable 0) = bank := by
  rw [select_eq,extract_patterns,patterns_eq,table_ok]

theorem layout_read (n d : Fixed.Entries) (s : ℤ) :
    descriptors (select n d s) = bank := by
  rw [select_eq,extract_patterns,patterns_eq,table_ok]

theorem multipliers_read (n d : Fixed.Entries) (s : ℤ) :
    (select n d s).map Prod.snd = multipliers n d s := by
  rw [select_eq,extract_amounts,coefficients]

theorem amounts_read (n d : Fixed.Entries) (s : ℤ)
    (h : (multipliers n d s).all (fun m => decide (|m| < 2^135)) = true) :
    smallMultipliers (select n d s) = true := by
  rw [← multipliers_read,List.all_map] at h
  exact h

theorem price_read (n d : Fixed.Entries) (s : ℤ) (q : Plan) (b : Batch)
    (h : q.accepts ((rebuild bank (multipliers n d s)).merge b) = true) :
    q.accepts ((bundle (select n d s)).merge b) = true := by
  rw [rebuild_eq,layout_read,multipliers_read]
  exact h

#print axioms bank_read
#print axioms layout_read
#print axioms multipliers_read
#print axioms amounts_read
#print axioms price_read

end CQC.Cover.Weyl.Rectangle.Scheme
