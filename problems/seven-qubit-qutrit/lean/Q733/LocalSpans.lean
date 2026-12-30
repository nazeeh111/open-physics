import Q733.FanoLines

/-!
Algebraic parts of the local error span argument. In particular, the
complex squares in the middle-degree calculation are bilinear squares.
The geometric reductions and operator inequalities are separate inputs.
-/
namespace Q733.LocalSpans
noncomputable section
open Finset
set_option maxHeartbeats 1800000

private theorem zero_square {a : ℂ} (e : a^2 = 0) : a = 0 := by
  rw [pow_two] at e
  exact (mul_eq_zero.mp e).elim id id

/-- The coefficient of a four-index difference for an additive array. -/
theorem four_difference (a b c d : ℂ) :
    (a+c)-(a+d)-(b+c)+(b+d)=0 := by ring

/-- Recover the additive array from two reference rows. -/
theorem recover_entry (p q r s w z : ℂ) (one : z+w=p+s)
    (two : z+w=q+r) :
    z=(p+q-w)/2+(r+s-w)/2 := by
  linear_combination one/2 + two/2

/-- The last two entries of a column of the inverse inclusion matrix
cannot coincide. -/
theorem inverse_jump (k a b : ℂ) (ha : a ≠ 0) (hk : k+1 ≠ 0)
    (relation : k*a+b=0) : b-a ≠ 0 := by
  intro h
  apply mul_ne_zero hk ha
  linear_combination relation - h

/-- The two terms left after subtracting the two inverse-matrix tests. -/
theorem variance_step (m a b A B : ℂ)
    (balance : a+(m-1)*b=0) (jump : a-b ≠ 0)
    (pairing : a*A+b*(B^2-A)=0) :
    m*A-B^2=0 := by
  apply (mul_eq_zero.mp (show (a-b)*(m*A-B^2)=0 by
    linear_combination m * pairing - B^2 * balance)).resolve_left jump

/-- Vanishing bilinear variances on all one-element deletions. -/
theorem delete_one {ι : Type} (s : Finset ι) (v : ι → ℂ)
    (m A B : ℂ) (size : (s.card : ℂ) = m)
    (sq : ∑ i ∈ s, (v i)^2 = A) (lin : ∑ i ∈ s, v i = B)
    (large : m-2 ≠ 0)
    (vanish : ∀ i ∈ s, (m-1)*(A-(v i)^2) - (B-v i)^2 = 0) :
    ∀ i ∈ s, m*v i=B := by
  have eq : ∑ i ∈ s, ((m-1)*A-B^2+2*B*v i-m*(v i)^2) = 0 := by
    apply sum_eq_zero
    intro i hi
    linear_combination vanish i hi
  rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← mul_sum, size, lin, sq] at eq
  have f : (m-2)*(m*A-B^2)=0 := by linear_combination eq
  have g := (mul_eq_zero.mp f).resolve_left large
  intro i hi
  apply sub_eq_zero.mp
  apply zero_square
  linear_combination (m-1)*g - m * vanish i hi

/-- An elementary pivot used when compressing two complementary strings. -/
theorem flag_rank (a b c d : ℂ) (nx : a*d-b*c ≠ 0)
    (p q : ℂ) (e : a*p+b*q=0) (f : c*p+d*q=0) :
    p=0 ∧ q=0 := by
  have h : (a*d-b*c)*p=0 := by linear_combination d*e - b*f
  have j : (a*d-b*c)*q=0 := by linear_combination a*f - c*e
  exact ⟨(mul_eq_zero.mp h).resolve_left nx, (mul_eq_zero.mp j).resolve_left nx⟩

/-- Four distinct hub lines. The six pair equations leave only two
coordinates for the four excitation vectors. -/
theorem four_lines (s t a b c d e f g h : ℂ)
    (h12 : d-a=0) (h13 : f+b-s*a=0) (h14 : h+b-t*a=0)
    (h23 : -e+d-s*c=0) (h24 : -g+d-t*c=0)
    (h34 : h-s*g+f-t*e=0) :
    d=a ∧ e=a-s*c ∧ f=s*a-b ∧ g=a-t*c ∧ h=t*a-b ∧ b=s*t*c := by
  refine ⟨sub_eq_zero.mp h12, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h12 - h23
  · linear_combination h13
  · linear_combination h12 - h24
  · linear_combination h14
  · linear_combination (h13 + h14 - h34 + s*h24 + t*h23 - (s+t)*h12)/2

/-- Triviality of a linear combination of the four excitation maps. -/
theorem four_maps (s t a b c d : ℂ)
    (nz : s*t ≠ 0) (distinct : s-t ≠ 0)
    (x : a+c+d=0) (y : s*t*a-s*t*c-s*t*d=0)
    (z : b-s*c-t*d=0) (w : b+s*c+t*d=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have ha : s*t*a=0 := by linear_combination (s*t*x+y)/2
  have a0 := (mul_eq_zero.mp ha).resolve_left nz
  have b0 : b=0 := by linear_combination (z+w)/2
  have hc : (s-t)*c=0 := by linear_combination w - b0 - t*x + t*a0
  have c0 := (mul_eq_zero.mp hc).resolve_left distinct
  refine ⟨a0,b0,c0,?_⟩
  linear_combination x - a0 - c0

/-- The two repeated pairs leave one common coefficient and two differences. -/
theorem repeated_lines (a b c d e f g h : ℂ)
    (ab : b+d=0) (cd : e+g=0)
    (ac : f-a=0) (ad : h-a=0) (bc : f-c=0) :
    c=a ∧ d= -b ∧ f=a ∧ g= -e ∧ h=a := by
  refine ⟨?_,?_,sub_eq_zero.mp ac,?_,sub_eq_zero.mp ad⟩
  · linear_combination ac - bc
  · linear_combination ab
  · linear_combination cd

def det3 (a b c d e f g h i : ℂ) : ℂ :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

/-- On two arbitrary triples of arguments the pairing of two alternating
linear forms has zero determinant. -/
theorem two_forms (x y z a b c u v w d e f : ℂ) :
    det3 (x*d-a*u) (x*e-a*v) (x*f-a*w)
      (y*d-b*u) (y*e-b*v) (y*f-b*w)
      (z*d-c*u) (z*e-c*v) (z*f-c*w) = 0 := by
  unfold det3
  ring

theorem scalar_pair (a : ℂ) (h : det3 a 0 0 0 a 0 0 0 a=0) : a=0 := by
  unfold det3 at h
  simp only [zero_mul, mul_zero, sub_zero, add_zero] at h
  by_contra n
  exact (mul_ne_zero n (mul_ne_zero n n)) h

theorem three_columns (a c e f : ℂ) (hn : a ≠ 0)
    (h : a*(3+c)+e=0) (k : a+e=0) (u : f+c=0) :
    c= -2 ∧ f=2 := by
  have q : a*(2+c)=0 := by linear_combination h-k
  have h0 := (mul_eq_zero.mp q).resolve_left hn
  constructor
  · linear_combination h0
  · linear_combination u-h0

/-- The scalar compression of a rank-at-most-two map on three columns
vanishes, using only its entries. -/
theorem low_rank_scalar (x y z a b c u v w d e f r : ℂ)
    (h1 : x*d-a*u=r) (h2 : y*e-b*v=r) (h3 : z*f-c*w=r)
    (u1 : x*e-a*v=0) (u2 : x*f-a*w=0) (u3 : y*d-b*u=0)
    (u4 : y*f-b*w=0) (u5 : z*d-c*u=0) (u6 : z*e-c*v=0) :
    r=0 := by
  apply scalar_pair
  have g := two_forms x y z a b c u v w d e f
  rw [h1,h2,h3,u1,u2,u3,u4,u5,u6] at g
  exact g

/-- The squared pair means on the two sites and their complement are
incompatible with a local field this large. -/
theorem field_gap (a b c t r s D : ℝ)
    (unit : r^2+s^2=1) (pair : t^2+s^2*(1+t)^2/2 ≤ a)
    (cross : D ≤ 2*b) (outside : 2/5 ≤ c)
    (total : 2*(a+b+c) < 1411/1000) :
    D < r^2*(1+t)^2 := by
  have p : r^2*(1+t)^2+s^2*(1+t)^2=(1+t)^2 := by
    linear_combination (1+t)^2 * unit
  nlinarith only [p,pair,cross,outside,total,sq_nonneg (3*t+1)]

theorem opposite_strings (d e u v : ℝ) (u0 : u= -d)
    (f : u+e=v) (g : u-e=v) (gap : d^2 < v^2) : False := by
  have a : d= -v := by linarith
  rw [a,neg_sq] at gap
  exact (lt_irrefl _) gap

theorem dimension_gap (u v : ℕ) (first : 11 ≤ u) (second : 12 ≤ v)
    (fit : 2*u+v ≤ 32) : False := by omega

end
end Q733.LocalSpans
