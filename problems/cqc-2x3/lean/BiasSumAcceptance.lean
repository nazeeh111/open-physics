import CQC.BiasSum

/-! Smoke test at the qubit Bloch coordinates (3/5,3/5), for
probability laws on three outcomes with arbitrary support. -/

open CQC.Paired CQC.BiasSum

example (Q R : Table (Fin 3) (3/5) (3/5))
    (F P L : ℝ → ℝ) {G₂ lx lz ex ez : ℝ}
    (h : Plane (j F P L) (3/5) (3/5))
    (hq : Q.gap (fun u v => F (u^2+v^2)-F (u^2)-F (v^2))+lx ≤ Real.log 2*G₂)
    (hr : R.gap (fun u v => F (u^2+v^2)-F (u^2)-F (v^2))+lz ≤ Real.log 2*G₂)
    (hx : (ex-R.var 0 1)/2+Q.gap (fun u _ => P u)-R.gap (fun _ v => L v) ≤ lx)
    (hz : (ez-Q.var 0 1)/2+R.gap (fun u _ => P u)-Q.gap (fun _ v => L v) ≤ lz)
    (he : Q.var (-d) 1/cost+R.var (-d) 1/cost ≤ ez+ex) :
    (Q.totalVar+R.totalVar)/(2000*Real.log 2) ≤ G₂ :=
  bits Q R F P L h h (paired_gap Q R F P L hq hr hx hz he)

example : CQC.Fisher.logMean 0 1 ≤ kernel 0 1 :=
  log_le_kernel le_rfl zero_le_one

example : 0 ≤ b (-1) ∧ 0 ≤ 1-e (-1) ∧
    (b (-1))^2+2*b (-1)*(1-e (-1))/3+(1-e (-1))^2 ≤ 1 :=
  weights (by norm_num)

#print axioms CQC.Paired.cost_pos
#print axioms CQC.Paired.log_le_kernel
#print axioms CQC.Paired.mix_paired
#print axioms CQC.Paired.form_le_cov
#print axioms CQC.Paired.mix_cov
#print axioms CQC.Paired.from_angle
#print axioms CQC.Paired.metric
#print axioms CQC.BiasSum.weights
#print axioms CQC.BiasSum.polynomials
#print axioms CQC.BiasSum.residual
#print axioms CQC.BiasSum.Table.plane_gap
#print axioms CQC.BiasSum.Table.square
#print axioms CQC.BiasSum.Table.identity
#print axioms CQC.BiasSum.paired_gap
#print axioms CQC.BiasSum.bits

#print axioms CQC.BiasSum.binary_bound
#print axioms CQC.BiasSum.coordinates
#print axioms CQC.BiasSum.information_le
#print axioms CQC.BiasSum.relative
