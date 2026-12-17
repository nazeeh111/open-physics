import CQC.Signals

#print axioms CQC.Signals.cut
#print axioms CQC.Signals.rotate
#print axioms CQC.Signals.sixth_single
#print axioms CQC.Signals.sixth_pair
#print axioms CQC.Signals.cubic
#print axioms CQC.Signals.tail
#print axioms CQC.Signals.closing_form
#print axioms CQC.Signals.gap
#print axioms CQC.Signals.bits
#print axioms CQC.Signals.deriv_slope
#print axioms CQC.Signals.radial_dominates
#print axioms CQC.Signals.tables
#print axioms CQC.Signals.coefficient
#print axioms CQC.Signals.second_variation
#print axioms CQC.Signals.relative_gap
#print axioms CQC.Signals.pole_losses
#print axioms CQC.Signals.pole_transfer
#print axioms CQC.Signals.absolute_cut

example (l w s y : ℝ) :
    CQC.Signals.polynomial l w s y + 465/10^6 * CQC.Signals.total l w s y ≤
      (l^2+w^2)/54 + (CQC.Signals.spectralFloor/4-8/600-1/9)*s^2 + y^2/24 :=
  CQC.Signals.closing_form l w s y
