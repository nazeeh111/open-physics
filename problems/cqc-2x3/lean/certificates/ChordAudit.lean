import CQC.ChordMaximum

/-! Check all 22 declarations of the physical construction and a
use of the sharp theorem for fixed measurement frames. -/
open CQC.Cover CQC.Cover.Physical

example (Q R : Setting) (hp : unbiased Q.first R.first)
    (s : ℝ) (hs : 0 < s) (hd : s ≤ 1) :
    IsGreatest (Readout.attainable Q R s) (Readout.best s) :=
  Readout.sharp_for_frames hp hs hd

#print axioms CQC.Cover.Readout.direction_square
#print axioms CQC.Cover.Readout.point_star
#print axioms CQC.Cover.Readout.point_square
#print axioms CQC.Cover.Readout.point_trace
#print axioms CQC.Cover.Readout.point_first
#print axioms CQC.Cover.Readout.point_second
#print axioms CQC.Cover.Readout.label_trace
#print axioms CQC.Cover.Readout.label_star
#print axioms CQC.Cover.Readout.label_square
#print axioms CQC.Cover.Readout.tagged_state
#print axioms CQC.Cover.Readout.scaled_psd
#print axioms CQC.Cover.Readout.tagged_born
#print axioms CQC.Cover.Readout.tagged_bias
#print axioms CQC.Cover.Readout.prepared_state
#print axioms CQC.Cover.Readout.prepared_first
#print axioms CQC.Cover.Readout.prepared_table
#print axioms CQC.Cover.Readout.prepared_second
#print axioms CQC.Cover.Readout.prepared_information
#print axioms CQC.Cover.Readout.exists_fixed
#print axioms CQC.Cover.Readout.attainable_upper
#print axioms CQC.Cover.Readout.attainable_ratio
#print axioms CQC.Cover.Readout.sharp_for_frames
