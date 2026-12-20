import CQC.SeparatedGram
import CQC.SeparatedLoss

open CQC.Separated

-- A single order must work on all test vectors. Use the numerical
-- constants at the boundary of the closed parameter domain.
example {w e f : ℝ} {p q : Axis} (wl : 2/5 ≤ w) (wh : w ≤ 1)
    (el : 0 ≤ e) (eh : e ≤ 93/500) (fl : 0 ≤ f) (fh : f ≤ 93/500)
    (hp : dot p p = 1) (hq : dot q q = 1) (tl : 0 ≤ dot p q)
    (hc : w^2*((p.z+q.z)^2/2-2*((p.z-q.z)^2/2)) ≤
      (1-3*dot p q)*(1-w^2)+2*(1+w)*(e+f)/(1-93/500)) :
    (∀ r : Axis, weight e p r + (107/500)*weight f q r ≤
        (4999/5000)*dot r r + shift w*(r.x^2+r.y^2)) ∨
    (∀ r : Axis, weight f q r + (107/500)*weight e p r ≤
        (4999/5000)*dot r r + shift w*(r.x^2+r.y^2)) :=
  CQC.Separated.comparison wl wh el eh fl fh hp hq tl hc

-- The no-carry argument for arbitrary nonnegative coordinates.
example (f : CQC.Packing.Formula) (h : f.pass = true)
    (x y : CQC.Packing.Point) (hx : x.Nonneg) (hy : y.Nonneg) :
    0 ≤ f.eval x y :=
  CQC.Packing.sign_of_pass h x y hx hy

-- The same upper-endpoint computation fails if the lower bound on
-- w is moved from 20/50 to 19/50 in the second box.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
example : (form 19 21 20 25 1 0 0).pass = false := by decide +kernel

-- From the two measured losses and a bound in one order to the gap in nats.
example {g dx dz vx vz mx mz : ℝ}
    (hx : dx - mx ≤ 2*g) (hz : dz - mz ≤ 2*g)
    (vx' : vx ≤ dx) (vz' : vz ≤ dz)
    (h : mx ≤ (1-7/100000)*dx ∨ mz ≤ (1-7/100000)*dz) :
    7/200000*min vx vz ≤ g :=
  to_gap hx hz vx' vz' h

-- A missing column is allowed. The rare-outcome lemma assumes t > 0.
example {t u l : ℝ} (ht : 0 < t) (lp : t*(1-l) ≤ 0) (up : u ≤ 0) :
    1000000*u ≤ t ∧ 999/1000 < l :=
  rare ht lp up (by linarith)

#print axioms CQC.Packing.terms_shape
#print axioms CQC.Packing.terms_length
#print axioms CQC.Packing.total_append
#print axioms CQC.Packing.total_rep
#print axioms CQC.Packing.total_cross
#print axioms CQC.Packing.tag_inc
#print axioms CQC.Packing.slot_cross
#print axioms CQC.Packing.terms_run
#print axioms CQC.Packing.values_cross
#print axioms CQC.Packing.terms_eval

#print axioms CQC.Packing.comparison

#print axioms CQC.Packing.tag_lt
#print axioms CQC.Packing.tag_unique
#print axioms CQC.Packing.code_zero
#print axioms CQC.Packing.decode_nn
#print axioms CQC.Packing.decode_word
#print axioms CQC.Packing.decode_list
#print axioms CQC.Packing.sign_of_pass

#print axioms CQC.Separated.intRow_eq
#print axioms CQC.Separated.intFinish_eq
#print axioms CQC.Separated.intForm_eq
#print axioms CQC.Separated.denEnd_pos

#print axioms CQC.Separated.box1
#print axioms CQC.Separated.box2
#print axioms CQC.Separated.box3
#print axioms CQC.Separated.box4
#print axioms CQC.Separated.box5
#print axioms CQC.Separated.box6
#print axioms CQC.Separated.box7
#print axioms CQC.Separated.box8
#print axioms CQC.Separated.box9
#print axioms CQC.Separated.box10
#print axioms CQC.Separated.box11
#print axioms CQC.Separated.box12
#print axioms CQC.Separated.box13
#print axioms CQC.Separated.box14

#print axioms CQC.Separated.row_eval
#print axioms CQC.Separated.on_box

#print axioms CQC.Separated.smallZero
#print axioms CQC.Separated.smallTwo
#print axioms CQC.Separated.smallEnd
#print axioms CQC.Separated.largeZero

#print axioms CQC.Separated.theta_pos
#print axioms CQC.Separated.bounds_shift
#print axioms CQC.Separated.bounds_num
#print axioms CQC.Separated.coeff_well
#print axioms CQC.Separated.blend_y
#print axioms CQC.Separated.slope
#print axioms CQC.Separated.ray_bound
#print axioms CQC.Separated.det_id
#print axioms CQC.Separated.choose
#print axioms CQC.Separated.geometry
#print axioms CQC.Separated.selector

#print axioms CQC.Separated.two_orders

#print axioms CQC.Separated.axis_bounds
#print axioms CQC.Separated.square_two
#print axioms CQC.Separated.norm_sum
#print axioms CQC.Separated.dominant
#print axioms CQC.Separated.comparison

#print axioms CQC.Separated.separate_ratio
#print axioms CQC.Separated.rare
#print axioms CQC.Separated.compression_floor
#print axioms CQC.Separated.frame_cap
#print axioms CQC.Separated.pick_order
#print axioms CQC.Separated.plane_to_metric
#print axioms CQC.Separated.to_gap
#print axioms CQC.Separated.trace_threshold
