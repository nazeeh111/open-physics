import Cloning.Cubic

/-!
# Integer verification of the fourth-order data

The matrix identities, their interpretation for trace words and
the passage from integer weights to direct sums are in the paper.
-/
namespace Cloning.MomentData

abbrev V := List ℤ
abbrev M := List V

structure Frame where
  signs : V
  vecs : M

structure Trial where
  diag : V
  frames : List Frame
  bob : List M

def q : ℤ := 100000000

def signs : M :=
  [[-1,1,1,1],[1,-1,1,1],[1,1,-1,1],[1,1,1,-1]]

def elem (v : V) (j : ℕ) := v.getD j 0
def row (a : M) (i : ℕ) := a.getD i []
def col (a : M) (j : ℕ) := a.map fun v => elem v j
def atM (a : M) (i j : ℕ) := elem (row a i) j
def had (v w : V) := List.zipWith (· * ·) v w
def dot (v w : V) := (had v w).sum
def scal (c : ℤ) (a : M) := a.map (fun r => r.map (c * ·))
def join (a b : M) := List.zipWith (List.zipWith (· + ·)) a b
def unit (n : ℕ) (c : ℤ) : M :=
  (List.range n).map fun i => (List.range n).map fun j => if i == j then c else 0
def gram (a b : M) : M := a.map fun r => b.map (dot r)
def tr (n : ℕ) (a : M) : M := (List.range n).map (col a)
def mult (a b : M) := gram a (tr b.length b)
def byCol (a : M) (v : V) := a.map (had v)
def traceMul (a b : M) := (List.zipWith dot a (tr b.length b)).sum
def tsq (a : M) := traceMul a a

def reflect (v : V) (x : V) : V :=
  List.zipWith (fun a b => dot v v * a - 2 * dot x v * b) x v

def frame (u : Frame) : M :=
  let start := List.zipWith (fun c r => r.map fun a => c*a) u.signs (unit 4 1)
  u.vecs.foldr (fun v a => a.map (reflect v)) start

def denom (u : Frame) := (u.vecs.map fun v => dot v v).prod

def frameOK (n : ℕ) (u : Frame) : Bool :=
  u.signs.length == n && u.signs.all (fun x => x*x == 1) &&
  u.vecs.length == n && u.vecs.all (fun v => v.length == 4) &&
  decide (0 < denom u) && gram (frame u) (frame u) == unit n ((denom u)^2)

def pd (a : M) : Bool :=
  let u := atM a 0 0
  let v := atM a 1 1
  let w := atM a 2 2
  let x := atM a 0 1
  let y := atM a 0 2
  let z := atM a 1 2
  decide (0 < u) && decide (x*x < u*v) &&
    (a.length == 2 || decide (0 < w*(u*v-x*x) - v*y*y - u*z*z + 2*x*y*z))

def valid (d : Trial) : Bool :=
  let n := d.diag.length
  (n == 2 || n == 3) && d.diag.all (fun x => decide (0 < x)) &&
    d.frames.length == 4 && d.bob.length == 4 && d.frames.all (frameOK n) &&
    d.bob.all (fun b => b.length == n && b.all (fun v => v.length == n) &&
      b == tr n b && pd (join (unit n q) b) && pd (join (unit n q) (scal (-1) b)))

def sums (l : List M) (d : V) (c : ℤ) : V :=
  let z := l.map (fun a => byCol a d)
  let a := z.getD 0 []
  let b := z.getD 1 []
  let h := z.getD 2 []
  let g := z.getD 3 []
  let v := z.map fun u => mult u u
  let w := v.foldl join (unit d.length 0)
  let j := (v.map tsq).sum
  let pair := tsq (mult a b) + tsq (mult a h) + tsq (mult a g) +
    tsq (mult b h) + tsq (mult b g) + tsq (mult h g)
  let diff := traceMul (mult a b) (mult h g) + traceMul (mult a b) (mult g h) +
      traceMul (mult a h) (mult b g)
  [c^2 * traceMul w (byCol (unit d.length 1) (had d d)),
   c^2 * (z.map fun y => tsq (byCol y d)).sum, j, tsq w - j, 2*pair, 8*diff]

def eval (d : Trial) : V :=
  let n := d.diag.length
  let x := had d.diag d.diag
  let D := (d.frames.map denom).prod
  let u := d.frames.map fun v => scal (D / denom v) (frame v)
  let a := List.zipWith (fun s v => gram (byCol v s) v) signs u
  let b := d.bob
  let c := D^2 * q
  let s1 := sums (a.map (scal q)) d.diag c
  let s2 := sums (b.map (scal (D^2))) d.diag c
  let v := tr 4 (u.foldl join (List.replicate n [0,0,0,0]))
  let k := (List.zipWith (fun r g => dot r (b.map fun t =>
    traceMul (byCol g x) (byCol t x))) signs a).sum
  let p := (List.zipWith (fun r m =>
    let y := had r x
    q * dot y y + dot y (m.map (dot y))) v b).sum
  [32 * c^4 * dot x x] ++ (List.zipWith (fun y z => 32 * (y-z)) s1 s2) ++
      [4*k*c^3, p*c^3]

def trial0 : Trial :=
  ⟨[81153241,85056642,45502018],
   [⟨[1,1,-1], [[-127338851,71402002,49496115,-41285299],[0,-152299120,-70839135,-47398512],[0,0,118209607,98328074]]⟩,
    ⟨[1,1,-1], [[-135118392,75712984,42368806,-35201234],[0,-164180170,-63860068,-42459364],[0,0,199670608,8109864]]⟩,
    ⟨[1,1,1], [[-135264929,59562529,62853030,-35470926],[0,-148386629,-76140809,-43142917],[0,0,-198857816,-15070906]]⟩,
    ⟨[1,1,-1], [[-140277119,71772648,49613471,-27657625],[0,-156630224,-73594684,-37105797],[0,0,132777143,-94475705]]⟩],
   [[[44120193,22131426,69731992],[22131426,91234755,-27617642],[69731992,-27617642,12981962]],
    [[80912806,-45947554,-36632492],[-45947554,-10607046,-88183401],[-36632492,-88183401,29694237]],
    [[99058449,-1953859,-6589685],[-1953859,95945434,-13674623],[-6589685,-13674623,53880274]],
    [[-44579139,80040077,37699009],[80040077,55200123,-16615075],[37699009,-16615075,53146161]]]⟩

def trial1 : Trial :=
  ⟨[31102905,83867866,83916533],
   [⟨[1,1,-1], [[-100002991,56442004,56183125,-60479391],[0,-174773549,3755001,-66293411],[0,0,181888548,57395694]]⟩,
    ⟨[1,1,-1], [[-100009449,19718485,67993558,-70626180],[0,-187657325,-20033003,-43759253],[0,0,175224406,65888456]]⟩,
    ⟨[1,1,-1], [[-100009557,68151229,19603058,-70506241],[0,-172687574,6965631,-68322738],[0,0,197469990,22351759]]⟩,
    ⟨[1,1,-1], [[-100005227,-68342099,-68087849,26332533],[0,-154695628,23867506,-80241700],[0,0,161781636,78632242]]⟩],
   [[[85659776,42955303,-28587482],[42955303,-90061613,-6614163],[-28587482,-6614163,-95598160]],
    [[89929466,18200702,-39767135],[18200702,67105452,71872054],[-39767135,71872054,-57034921]],
    [[89885434,43795473,-1601433],[43795473,-89631881,6934111],[-1601433,6934111,99746443]],
    [[99999716,131455,197146],[131455,38446265,-92313958],[197146,-92313958,-38445984]]]⟩

def trial2 : Trial :=
  ⟨[38696509,99434657],
   [⟨[-1,-1], [[189250634,-31942145,29198164,-12707908],[0,111494052,-71731984,68719788]]⟩,
    ⟨[-1,-1], [[180025289,-8324344,54813271,-22850904],[0,104320631,-75585162,65331581]]⟩,
    ⟨[-1,-1], [[119433163,-40991743,-73047165,-51050376],[0,128815844,6772991,95518447]]⟩,
    ⟨[-1,-1], [[120713494,-33058801,53960496,74607853],[0,124113257,-96788565,-7108065]]⟩],
   [[[99999997,0],[0,99999997]],
    [[-33835644,-94056885],[-94056885,33707916]],
    [[99999997,0],[0,99999997]],
    [[99999997,0],[0,99999997]]]⟩

def trial3 : Trial :=
  ⟨[30577091,83913440,83897096],
   [⟨[1,1,-1], [[-100000021,56098085,56122622,-60854385],[0,-175058977,3477592,-65985273],[0,0,181999531,57237024]]⟩,
    ⟨[1,1,-1], [[-100000064,19395907,67803308,-70897886],[0,-187840241,-20174832,-43325145],[0,0,175371532,65720105]]⟩,
    ⟨[1,1,-1], [[-100000065,67785091,19399276,-70914382],[0,-173032852,6682829,-67981926],[0,0,197546095,22017252]]⟩,
    ⟨[1,1,-1], [[-100000036,-68286103,-68318470,25876532],[0,-154492183,24040958,-80328291],[0,0,161381924,78944661]]⟩],
   [[[87413208,40416755,-26933555],[40416755,-91283887,-5808379],[-26933555,-5808379,-96129318]],
    [[91086146,17118902,-37553383],[17118902,67123429,72120648],[-37553383,72120648,-58209578]],
    [[91074432,41272590,-1421474],[41272590,-90848050,6573020],[-1421474,6573020,99773615]],
    [[99999986,25935,38835],[25935,38313472,-92369240],[38835,-92369240,-38313461]]]⟩

def trial4 : Trial :=
  ⟨[38293402,99458039],
   [⟨[-1,-1], [[189581970,-30836440,29124820,-13263838],[0,111026726,-71718384,68810498]]⟩,
    ⟨[-1,-1], [[179716483,-9143700,55448591,-22070994],[0,104444697,-75798038,65076126]]⟩,
    ⟨[-1,-1], [[115885628,-39790116,-75733130,-49283736],[0,128547231,9562630,95360430]]⟩,
    ⟨[-1,-1], [[117028898,-31847582,52073813,77356746],[0,123718104,-96636035,-9946273]]⟩],
   [[[99999997,0],[0,99999997]],
    [[-28617061,-95719151],[-95719151,28352189]],
    [[99999997,0],[0,99999997]],
    [[99999997,0],[0,99999997]]]⟩

def trial5 : Trial :=
  ⟨[82602770,82601830,51232704],
   [⟨[1,1,-1], [[-100559322,70709245,70709466,-247531],[0,-150436701,-50433516,70089940],[0,0,132947618,94416389]]⟩,
    ⟨[-1,-1,-1], [[100201987,71505359,69906377,-203462],[0,151058650,49127179,70565818],[0,0,194426600,32918340]]⟩,
    ⟨[-1,-1,1], [[100199354,69905064,71506657,-200830],[0,149126460,51056756,70567688],[0,0,-194195397,-33574203]]⟩,
    ⟨[-1,-1,-1], [[100245355,70709269,70709490,554231],[0,149153342,49156839,71885702],[0,0,134080174,-94013519]]⟩],
   [[[-3986802,-127355,99673523],[-127355,99999841,122073],[99673523,122073,4460841]],
    [[99999948,-71136,68205],[-71136,-3943775,99660203],[68205,99660203,4446835]],
    [[99999957,-64817,62132],[-64817,-4055460,99744804],[62132,99744804,4387271]],
    [[-4068647,-125776,99735998],[-125776,99999845,120540],[99735998,120540,4416266]]]⟩

def trial6 : Trial :=
  ⟨[82602123,82601930,51234995],
   [⟨[1,1,-1], [[-100425336,70712002,70707875,-167876],[0,-149972182,-49962039,70757160],[0,0,133368414,94268494]]⟩,
    ⟨[-1,-1,-1], [[100172764,70790874,70629962,-175662],[0,150437036,49738607,70584534],[0,0,194282148,33329815]]⟩,
    ⟨[-1,-1,1], [[100171493,70632068,70788779,-174377],[0,149734959,50439388,70585423],[0,0,-194336248,-33176380]]⟩,
    ⟨[-1,-1,-1], [[100166756,70712005,70707880,424450],[0,149735212,49739559,71080131],[0,0,133568898,-94197288]]⟩],
   [[[-1365641,101538,99575097],[101538,99999895,-99745],[99575097,-99745,2183812]],
    [[99999747,159160,-156405],[159160,-1324932,99571173],[-156405,99571173,2152226]],
    [[99999722,167097,-164119],[167097,-1395851,99588904],[-164119,99588904,2185836]],
    [[-1416543,103516,99588270],[103516,99999891,-101650],[99588270,-101650,2207037]]]⟩

def examples : List Trial := [trial0, trial1, trial2, trial3, trial4, trial5, trial6]

def data : M := tr 9 (examples.map eval)

def features : M := (data.drop 1).take 6

/-- Candidate weights by fraction-free elimination. The direct checks below
do not need any assumption on the success of division or on the pivots. -/
def nullVector : ℕ → M → ℤ → V
  | 0, _, p => [p]
  | k+1, m, p =>
    let h := row m 0
    let y := elem h 0
    let a := m.tail.map (fun t => List.zipWith
      (fun x z => (y*x - elem t 0*z) / p) t.tail h.tail)
    let u := nullVector k a y
    (-(dot h.tail u) / y) :: u

def weights : V :=
  let w := nullVector 6 features 1
  if elem w 0 < 0 then w.map (- ·) else w

def total (i : ℕ) := dot weights (row data i)

def checks : Bool :=
  examples.all valid && examples.length == 7 &&
    (examples.map (fun d => d.diag.length)).sum == 19 &&
    data.length == 9 && data.all (fun v => v.length == 7) &&
    weights.length == 7 && weights.all (fun w => decide (0 < w)) &&
    (row data 0).all (fun z => decide (0 < z)) &&
    features.all (fun f => dot weights f == 0)

def margin (t k p : ℤ) : Bool :=
  let a : ℤ := 51970425
  let c : ℤ := 10000000
  let num := (2*c*k-a*t)*(a-c)+16*c*c*p
  let den := 2*c*t*(a-c)
  decide (0 < t) && decide (0 ≤ p) && decide (95598 * den < 10^9 * num)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
theorem certificate :
    (checks && margin (total 0) (total 7) (total 8)) = true := by decide +kernel

end Cloning.MomentData
