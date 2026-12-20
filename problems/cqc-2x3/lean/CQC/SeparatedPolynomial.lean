import CQC.Radial

/-! Real expressions in the two-dimensional comparison. The symbols
cap, floor and debit are fixed rational constants. -/
noncomputable section
namespace CQC.Separated

def k : ℝ := 107/500
def floorVal : ℝ := 4999/5000
def credit : ℝ := 41/50
def cap : ℝ := 93/500

def theta (w : ℝ) := floorVal * (1/3 + w^2/5 + w^4/7)
def shift (w : ℝ) := w^2 * theta w
def main (e : ℝ) := 1 - (credit + 1/credit)*e
def rem (e f : ℝ) := floorVal - (e+k*f)/credit
def lnum (w e f : ℝ) := rem e f + shift w - main e
def jnum (w e f : ℝ) := rem e f + shift w - k*main f
def paired (w e f : ℝ) := jnum w e f * main e
def other (w e f : ℝ) := k*lnum w e f * main f
def divi (w e f : ℝ) := paired w e f - other w e f
def mid (w e f : ℝ) := (paired w e f + other w e f)/2
def mix (t e f : ℝ) := k*t*main e*main f
def price (w e f t : ℝ) :=
  rem e f*(lnum w e f * jnum w e f - t*mix t e f)

structure Coeff where
  m : ℝ
  p : ℝ
  q : ℝ
  s : ℝ

def coeffs (w e f t : ℝ) : Coeff :=
  ⟨divi w e f, mid w e f + mix t e f, mid w e f - mix t e f, price w e f t⟩

def capNum (w e f t : ℝ) :=
  (1-3*t)*(1-w^2)+2*(1+w)*(e+f)/(1-cap)+2*w^2*(1-t)

def blend (u v : Coeff) (z i : ℝ) : Coeff :=
  ⟨u.m*v.m, (1-z)*u.p*v.m+(1+z)*v.p*u.m-z*i*u.m*v.m,
   (1-z)*u.q*v.m+(1+z)*v.q*u.m-z*(2-i)*u.m*v.m,
   (1-z)*u.s*v.m+(1+z)*v.s*u.m⟩

def score (a : Coeff) (w t n : ℝ) :=
  a.s*(3-t)-theta w*(a.p*(1+t)*n+a.q*(1-t)*(w^2*(3-t)-n))

def bound (w e f t z i u : ℝ) :=
  score (blend (coeffs w e f t) (coeffs w f e t) z i) w t ((1-u)*capNum w e f t)

def intRow (D T₀ T U W H e E₀ f F₀ : ℝ) : Coeff :=
  let m := 204959*U-250000*e*F₀-53500*f*E₀
  let A := 205000*E₀-418100*e
  let B := 205000*F₀-418100*f
  let c := 500*(m*D+205000*U*W*W*H)
  let L := c-500*A*D*F₀
  let K := c-107*B*D*E₀
  let M := 500*K*A*F₀-107*L*B*E₀
  let S := 500*K*A*F₀+107*L*B*E₀
  let J := 53500*D*A*B*U
  ⟨M, S*T₀+2*J*T, S*T₀-2*J*T, m*(L*K*T₀*T₀-J*D*T*T)⟩

def intH (W₀ W : ℝ) :=
  4999*(35*W₀*W₀*W₀*W₀+21*W₀*W₀*W*W+15*W*W*W*W)

def intFinish (r s : Coeff) (W₀ W E₀ E F₀ G T₀ T z i u : ℝ) : ℝ :=
  let U := E₀*F₀
  let H := intH W₀ W
  let C := 2*((8-z)*r.s*s.m+(8+z)*s.s*r.m)
  let P := (8-z)*r.p*s.m+(8+z)*s.p*r.m-(2*z*i)*r.m*s.m*T₀
  let J := (8-z)*r.q*s.m+(8+z)*s.q*r.m-(2*z*(2-i))*r.m*s.m*T₀
  let N := (1-u)*(407*(T₀-3*T)*(W₀*W₀-W*W)*U+
      1000*(W₀+W)*W₀*(E*F₀+E₀*G)*T₀+814*(T₀-T)*W*W*U)
  let R := 407*W*W*(3*T₀-T)*U-N
  407*C*(3*T₀-T)-205000*H*(P*(T₀+T)*N+J*(T₀-T)*R)

def intForm (W₀ W E₀ E F₀ G T₀ T z i u : ℝ) : ℝ :=
  let D := 525000*W₀*W₀*W₀*W₀*W₀*W₀
  let H := intH W₀ W
  let r := intRow D T₀ T (E₀*F₀) W H E E₀ G F₀
  let s := intRow D T₀ T (E₀*F₀) W H G F₀ E E₀
  intFinish r s W₀ W E₀ E F₀ G T₀ T z i u

def denD : ℝ := 525000*50^6
def denC : ℝ := 205000*500*500
def denM : ℝ := 500^2*denC^2*denD
def denS : ℝ := denM*denC*denD*80^2
def denEnd : ℝ := 407*16*denS*denM*80

def amplify (a : Coeff) : Coeff :=
  ⟨denM*a.m, 160*denM*a.p, 160*denM*a.q, denS*a.s⟩

private theorem intH_eq (w : ℝ) :
    intH 50 (50*w) = (525000*50^4)*theta w := by
  unfold intH theta floorVal
  ring

set_option maxHeartbeats 1600000

theorem intRow_eq (w e f t : ℝ) :
    intRow denD 80 (80*t) (500*500) (50*w) (intH 50 (50*w)) (500*e) 500 (500*f) 500 =
    amplify (coeffs w e f t) := by
  rw [intH_eq]
  simp only [intRow, amplify,coeffs,denM,denC,denD,denS,price,mix,mid,divi,paired,other,
    lnum,jnum,main,rem,k,credit,floorVal,shift, Coeff.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

private theorem n_eq (w e f t : ℝ) :
    407*(80-3*(80*t))*(50*50-50*w*(50*w))*(500*500)+
    1000*(50+50*w)*50*(500*e*500+500*(500*f))*80+
    814*(80-80*t)*(50*w)*(50*w)*(500*500) =
    (407*50^2*80*500^2)*capNum w e f t := by
  unfold capNum cap
  ring

theorem intFinish_eq (w e f t z i u : ℝ) (p q : Coeff) :
    intFinish (amplify p) (amplify q) 50 (50*w) 500 (500*e)
      500 (500*f) 80 (80*t) z i u =
    denEnd * score (blend p q (z/8) i) w t ((1-u)*capNum w e f t) := by
  simp only [intFinish, intH_eq,n_eq,amplify,score,blend,denEnd,denS,denM,denC,denD]
  ring

theorem intForm_eq (w e f t z i u : ℝ) :
    intForm 50 (50*w) 500 (500*e) 500 (500*f) 80 (80*t) z i u =
      denEnd * bound w e f t (z/8) i u := by
  unfold intForm
  have hd : (525000*50*50*50*50*50*50:ℝ) = denD := by unfold denD; norm_num
  simp only [hd, intRow_eq]
  exact intFinish_eq w e f t z i u (coeffs w e f t) (coeffs w f e t)

theorem denEnd_pos : 0 < denEnd := by
  unfold denEnd denS denM denC denD
  norm_num

end CQC.Separated
