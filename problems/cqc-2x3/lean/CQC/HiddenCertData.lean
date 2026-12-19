import Init

/-! Non-normalized fractions and a dyadic decision tree. All tests
reduce to arithmetic on integers and natural numbers. -/

namespace CQC.Hidden.Cert

structure F where
  p : Nat
  m : Nat
  d : Nat
  pos : 0 < d

instance {n : Nat} : OfNat F n := ⟨⟨n,0,1,Nat.zero_lt_one⟩⟩
instance : Add F := ⟨fun a b => ⟨a.p*b.d+b.p*a.d,a.m*b.d+b.m*a.d,a.d*b.d,
  Nat.mul_pos a.pos b.pos⟩⟩
instance : Sub F := ⟨fun a b => ⟨a.p*b.d+b.m*a.d,a.m*b.d+b.p*a.d,a.d*b.d,
  Nat.mul_pos a.pos b.pos⟩⟩
instance : Mul F := ⟨fun a b => ⟨a.p*b.p+a.m*b.m,a.m*b.p+a.p*b.m,a.d*b.d,
  Nat.mul_pos a.pos b.pos⟩⟩

def inverse (a : F) : F :=
  if h : a.m < a.p then
    ⟨a.d,0,a.p-a.m,Nat.sub_pos_of_lt h⟩
  else if k : a.p < a.m then
    ⟨0,a.d,a.m-a.p,Nat.sub_pos_of_lt k⟩
  else 0

instance : Div F := ⟨fun a b => a*inverse b⟩

def fr (i n : Nat) : F := ⟨i,0,n+1,Nat.zero_lt_succ _⟩

def ble (a b : F) : Bool := Nat.ble (a.p*b.d+b.m*a.d) (b.p*a.d+a.m*b.d)

def low (a b : F) : F := if ble a b then a else b
def high (a b : F) : F := if ble a b then b else a
def sq (a : F) := a*a
def ca : F := 790674/1000000
def cb : F := 790681/1000000

def pol (a b c d e y : F) := a+b*y+c*sq y+d*sq y*y+e*sq (sq y)
def fl (s : F) :=
  let t := 1-s
  pol 114064 1202984 1922874 572519 16384 t /
    pol 40320 725760 1905120 1058400 99225 t
def fu (s : F) :=
  let t := 1-s
  pol 560 42472 125634 54511 2048 t /
    pol 0 20160 105840 88200 11025 t
def dl (s : F) :=
  let t := 1-s
  pol 19600 82968 45534 2048 0 t /
    (2*pol 20160 105840 88200 11025 0 t)
def du (s : F) :=
  let t := 1-s
  pol 40320 652016 1354152 489678 16384 t /
    (2*pol 40320 725760 1905120 1058400 99225 t)
def el (s : F) :=
  let t := 1-s
  pol 80640 1411200 3265392 1319736 49152 t /
    (4*pol 40320 725760 1905120 1058400 99225 t)
def eu (s : F) :=
  let t := 1-s
  pol 40320 193200 120696 6144 0 t /
    (4*pol 20160 105840 88200 11025 0 t)

def radius (p b : F) := p+(1-p)*b
def avg (p d e : F) := (1-p)*d+2*p*e
def center (s : F) := fl s - cb - 4*s*sq (du s)/avg s (du s) (el s)

def mFloor (p b : F) :=
  let s := radius p b
  high (fl s-cb*fu b) ((1-cb)*fl s+cb*(fl p-1))
def near (p P b B d D : F) :=
  let s := radius p b
  let t := radius P B
  high 0 (high (if ble (3/8) d then center s else 0)
    (if ble D (3/8) then center t else 0))

def patch (p P b B : F) : Bool :=
  let s := radius p b
  let t := radius P B
  let d := dl s
  let e := el s
  let D := du t
  let E := eu t
  let x := sq d/avg P d E
  let X := sq D/avg p D e
  let y := d*e/avg P d e
  let m := d-cb*(1-p)*du B
  let n := y-cb*(1-p)*eu B
  let S := low ((1-b)*m+2*b*n) ((1-B)*m+2*B*n)
  let j := 4*(1-p)*high (sq (x-cb*du B)) (sq (X-ca*dl b))
  !ble S 0 &&
    (!ble ((mFloor p b-4*P*X)*S) (B*j) ||
     (!ble 1 B &&
      (let R := near p P b B d D
       let k := 4*(1-P)*d*sq d/(avg t D E*avg P D E)-cb*(fu B-1)/B
       ble 0 (R*S+low (b*(k*S-j)) (B*(k*S-j))))))

def ok (i j n : Nat) : Bool :=
  patch (fr i n) (fr (i+1) n) (fr j n) (fr (j+1) n)

def check : Nat → Nat → Nat → Nat → Bool
  | 0,i,j,n => ok i j n
  | k+1,i,j,n => ok i j n ||
      (check k (2*i) (2*j) (2*n+1) && check k (2*i) (2*j+1) (2*n+1) &&
       check k (2*i+1) (2*j) (2*n+1) && check k (2*i+1) (2*j+1) (2*n+1))

end CQC.Hidden.Cert
