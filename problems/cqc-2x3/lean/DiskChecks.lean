import CQC.DiskCover
import CQC.DiskStripChecks

/-! Dependencies of the numerical rules, the checks on degenerate
input and the transfer to the recorded disk proposition. -/

#print axioms CQC.Cover.Vertical.kernel_bonus
#print axioms CQC.Cover.Vertical.extra_support
#print axioms CQC.Cover.Vertical.Shape.enhanced_lower
#print axioms CQC.Cover.Vertical.Shape.enhanced_truncated

#print axioms CQC.Cover.Vertical.Horizontal.chord
#print axioms CQC.Cover.Vertical.Horizontal.tangent_le
#print axioms CQC.Cover.Vertical.Horizontal.horizontal_minorant
#print axioms CQC.Cover.Vertical.Horizontal.Strip.endpoint_ok
#print axioms CQC.Cover.Vertical.Horizontal.Strip.sound
#print axioms CQC.Cover.Vertical.Horizontal.first_valid
#print axioms CQC.Cover.Vertical.Horizontal.first_bound
#print axioms CQC.Cover.Vertical.Horizontal.outside_pivot
#print axioms CQC.Cover.Vertical.Horizontal.single
#print axioms CQC.Cover.Vertical.Horizontal.negative_control

#print axioms CQC.Cover.Vertical.Arithmetic.contains
#print axioms CQC.Cover.Vertical.Arithmetic.table_ok
#print axioms CQC.Cover.Vertical.Arithmetic.diff_ok
#print axioms CQC.Cover.Vertical.Arithmetic.Frame.Has.rhs
#print axioms CQC.Cover.Vertical.Arithmetic.Rule.sound
#print axioms CQC.Cover.Vertical.Arithmetic.fits_ok
#print axioms CQC.Cover.Vertical.Arithmetic.far_ok
#print axioms CQC.Cover.Vertical.Arithmetic.contact_ok
#print axioms CQC.Cover.Vertical.Arithmetic.enough_ok
#print axioms CQC.Cover.Vertical.Arithmetic.near_ok
#print axioms CQC.Cover.Vertical.Arithmetic.gain_ok
#print axioms CQC.Cover.Vertical.Arithmetic.moving_ok
#print axioms CQC.Cover.Vertical.Arithmetic.Seed.Has.frame
#print axioms CQC.Cover.Vertical.Arithmetic.test_ok
#print axioms CQC.Cover.Vertical.Arithmetic.Probe.sound
#print axioms CQC.Cover.Vertical.Arithmetic.Ticket.sound

#print axioms CQC.Cover.Boxes.Recorded.Sweep.Line.sound
#print axioms CQC.Cover.Boxes.Recorded.Sweep.covers_iff
#print axioms CQC.Cover.Boxes.Recorded.Sweep.combine
#print axioms CQC.Cover.Boxes.Recorded.Sweep.energy_rescale
#print axioms CQC.Cover.Boxes.Recorded.Sweep.cleared_ok
#print axioms CQC.Cover.Boxes.Recorded.Sweep.reverse_eq
#print axioms CQC.Cover.Boxes.Recorded.Sweep.first_zero
#print axioms CQC.Cover.Boxes.Recorded.Sweep.entry_value
#print axioms CQC.Cover.Boxes.Recorded.Sweep.ordinary_has
#print axioms CQC.Cover.Boxes.Recorded.Sweep.tail_has
#print axioms CQC.Cover.Boxes.Recorded.Sweep.second_has
#print axioms CQC.Cover.Boxes.Recorded.Sweep.free_has
#print axioms CQC.Cover.Boxes.Recorded.Sweep.free_transfer
#print axioms CQC.Cover.Boxes.Recorded.Sweep.piece_ok
#print axioms CQC.Cover.Boxes.Recorded.Sweep.supports
#print axioms CQC.Cover.Boxes.Recorded.Sweep.visit_ok
#print axioms CQC.Cover.Boxes.Recorded.Sweep.across
