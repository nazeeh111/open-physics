import CQC.GramTables

/-! Compact controls for a checked coefficient identity. -/

noncomputable section
namespace CQC.Cover.Packed
open Finset

/-- The proof permits arbitrary switch plans. Each input here carries
256 plans in 40-bit slots. The extra space is introduced only when the
kernel evaluates a concrete certificate. -/
def widen (x : ℕ) :=
  let x := insertGaps 224 40 256 128 x
  let x := insertGaps 224 40 256 64 x
  let x := insertGaps 224 40 256 32 x
  let x := insertGaps 224 40 256 16 x
  let x := insertGaps 224 40 256 8 x
  let x := insertGaps 224 40 256 4 x
  let x := insertGaps 224 40 256 2 x
  insertGaps 224 40 256 1 x

structure Plan where
  pieces : List ℕ
  jumps : List ℕ

def Plan.control (q : Plan) := collect (224*256) (q.pieces.map widen)
def Plan.accepts (q : Plan) (p : Batch) := p.verified q.control q.jumps

theorem Plan.balance {q : Plan} {p : Batch} (h : q.accepts p = true)
    {f : ℕ → ℂ} (hf : Respect f) : p.eval f = 0 :=
  Batch.zero h hf

def Batch.void (n : ℕ) : Batch := ⟨n,repeatWord width n center⟩

theorem void_eval (n : ℕ) (f : ℕ → ℂ) : (Batch.void n).eval f = 0 := by
  have hc : center < 2^width := by decide +kernel
  simp only [Batch.eval,Batch.void,evaluate]
  apply sum_eq_zero
  intro i hi
  have e : amount center = 0 := by decide +kernel
  change contribution f (word width (repeatWord width n center) i) = 0
  rw [repeating hc (mem_range.mp hi),contribution,e,Int.cast_zero,zero_mul]

def Plan.proves (q : Plan) (p r : Batch) (extra : ℕ) :=
  q.accepts ((p.merge r).merge (.void extra))

theorem Plan.agreement {q : Plan} {p r : Batch} {n : ℕ} (h : q.proves p r n = true)
    {f : ℕ → ℂ} (hf : Respect f) : p.eval f + r.eval f = 0 := by
  have e := q.balance (p := (p.merge r).merge (.void n)) h hf
  rwa [Batch.eval_merge,Batch.eval_merge,void_eval,add_zero] at e

end CQC.Cover.Packed
