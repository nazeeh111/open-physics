"""Propose exact checkpoints for moving probes of a tail rectangle.

The kernel verifies the proposed coordinates, each step and the final
Boolean against the original input. This generator is outside the proof.
Pass an actual address, its box and its serialized backward tree, as in
kernel_batch.archive. Every split on the path must be a line split.
"""
from pathlib import Path
import re

U = 1 << 43
NS = "CQC.Cover.Boxes.Recorded.Concrete.Checked"
AXES = ((1, 1), (1, 2), (2, 2), (1, 3), (2, 3), (3, 3))


def require(p, why):
    if not p:
        raise ValueError(why)


class Jet:
    __slots__ = ("co", "lo", "hi", "lin", "quad", "size", "mag")

    def __init__(self, coeff, lo=0, hi=0):
        require(len(coeff) == 10 and lo <= hi, "quadratic")
        self.co = tuple(coeff)
        self.lo, self.hi = lo, hi
        self.lin = sum(map(abs, coeff[1:4]))
        self.quad = sum(map(abs, coeff[4:]))
        self.size = abs(coeff[0])+self.lin+self.quad
        self.mag = max(hi, -lo)

    def __add__(self, other):
        return Jet([x+y for x,y in zip(self.co, other.co)], self.lo+other.lo, self.hi+other.hi)

    def __sub__(self, other):
        return Jet([x-y for x,y in zip(self.co, other.co)], self.lo-other.hi, self.hi-other.lo)

    def __mul__(self, other):
        p, q = self.co, other.co
        out = [p[0]*q[0]]
        out.extend(p[0]*q[i]+q[0]*p[i] for i in (1, 2, 3))
        for k, (i, j) in enumerate(AXES, 4):
            out.append(p[0]*q[k]+q[0]*p[k]+p[i]*q[j]+(p[j]*q[i] if i != j else 0))
        loss = self.lin*other.quad + self.quad*(other.lin+other.quad)
        err = loss + self.size*other.mag + (other.size+other.mag)*self.mag
        rem = 5-((-err)//U)
        return Jet([(x+U//2)//U for x in out], -rem, rem)

    def __str__(self):
        return "⟨⟨"+",".join(map(str, self.co))+f"⟩,⟨{self.lo},{self.hi}⟩⟩"

    def same(self, other):
        return (self.co, self.lo, self.hi) == (other.co, other.lo, other.hi)


def constant(x):
    return Jet([x]+[0]*9)


def ratio(a, b):
    require(b > 0, "denominator")
    x, y = a*U//b, -((-a*U)//b)
    m = (x+y)//2
    return Jet([m]+[0]*9, x-m, y-m)


def axis(a, b, dim):
    require(a <= b and dim in (1, 2, 3), "axis")
    m = (a+b)//2
    out = [m]+[0]*9
    out[dim] = max(m-a, b-m)
    return Jet(out)


O, Z, C = constant(U), constant(0), ratio(79, 100)


def linear(l, h, dim):
    return ratio(l, 10**8) + axis(0, U, dim)*ratio(h-l, 10**8)


def step_f(s, t, z, i, state):
    l, r, p, q, two, second, dx, f, m, wr, wp, w = state
    left, right = s*l, t*r
    y = z*two + ratio(i+1, 1)*l
    e = ratio(1, 2*i+3)
    return (left, right, (s+t)*p+right, (s+t)*q+left, y,
            (z+t)*second+ratio(i+2, 1)*q+y, (z+t)*dx+p,
            f+second*ratio(1, i+2)*e, m+dx*e,
            t*wr, (z+t)*wp+t*wr, w+(wp-C*ratio(i+1, 1)*wr)*e)


def step_r(t, z, r, i, state):
    l, q, one, two, second, dy, g, n, wr, wp, w = state
    x = r*one+l
    y = r*two+ratio(i+1, 1)*l
    e = ratio(1, 2*i+3)
    return (t*l, (t+z)*q+t*l, x, y,
            (r+z)*second+ratio(i+2, 1)*q+y, (z+r)*dy+q+x,
            g+(second*ratio(1, i+2)-C*two)*e, n+(dy-C*ratio(i+1, 1)*one)*e,
            r*wr, (z+r)*wp+r*wr, w+(wp-C*ratio(i+1, 1)*wr)*e)


def line(tree, path):
    """Decode the exact path. Neither order nor multiplier is guessed."""
    require(re.fullmatch("[01]*", path), "directions")
    found = {}
    stream = iter(tree.splitlines())

    def go(bits):
        row = next(stream, None)
        require(row and len(bits) < 80, "incomplete")
        if row == "u":
            go(bits+"0")
            go(bits+"1")
        else:
            require(row.startswith("p "), "non-horizontal split")
            found[bits] = row.split()

    go("")
    require(next(stream, None) is None and path in found, "missing or surplus")
    selected = found[path]
    require(len(selected) == 7 and selected[2] == "M", "moving ticket")
    require(len({v[1] for v in found.values()}) == 1, "contact order")
    a, n, k, b = map(int, selected[3:])
    require(0 <= a < U and 0 < n <= 6000 and 0 < k <= 6000, "moving orders")
    return a, n, k, b


def point(box, path, b):
    l, h, d, t = box
    X = linear(d, t, 2)
    S = X*X
    Y = linear(l, h, 1)
    T = Y*Y
    lo, hi = -U, U
    for j in path:
        if j == "0":
            hi = (lo+hi)//2
        else:
            lo = (lo+hi)//2
    u = axis(lo, hi, 3)
    shift = O+constant(b)*(u-X)
    return S, T, u*u, T*(shift*shift)


def literal(v):
    return "⟨"+",\n    ".join(map(str,v))+"⟩"


def plan(box, path, value, size):
    require(type(size) is int and size > 0, "chunk")
    a, n, k, b = value
    S, T, W, R = point(box, path, b)
    for tag, init, step, limit, inputs in [
            ("F", (O, O, O, O, Z, Z, Z, Z, Z, O, O, Z), step_f, n, (S, T, W)),
            ("R", (O, O, Z, Z, Z, Z, Z, Z, O, O, Z), step_r, k, (T, W, R))]:
        prev = 0
        y = init
        for i in range(limit):
            y = step(*inputs, i, y)
            if i+1-prev == size or i+1 == limit:
                yield tag, prev, i+1, y
                prev = i+1


def script(ns, imports, body, names):
    top = "".join("import CQC."+p+"\n" for p in imports)
    return top+f"""
noncomputable section
namespace {ns}
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic
open Fragments
set_option maxRecDepth 131072
set_option maxHeartbeats 1600000000
set_option synthInstance.maxSize 8192

{body.rstrip()}

end {ns}
"""+"".join(f"#print axioms {ns}.{name}\n" for name in names)


def modules(i, entry, path, size=64, group=1, prefix="Move"):
    """Each module uses the exact preceding equality. No guessed theorem enters the join."""
    label, record, tree, front = entry
    require(type(i) is int and 992 <= i < 1272 and label.startswith("rT") and
            front is None and re.fullmatch("[A-Z][a-zA-Z0-9]*", prefix), "tail header")
    require(type(group) is int and group > 0, "group size")
    a, n, k, b = value = line(tree, path)
    box = record["box"]
    S, T, W, R = point(box, path, b)
    kid = f"{prefix}{i}Path{path or 'Root'}"
    ns = NS+f".Cost{i}."+kid
    part = f"ProofDisk{i:04d}Part50000"
    half = "(I.sym unit)"+"".join(".firstHalf" if j == "0" else ".lastHalf" for j in path)
    bits = "["+",".join("false" if j == "0" else "true" for j in path)+"]"
    start = f"""noncomputable def interval : I := {half}
noncomputable def frame : Frame :=
  let d := source
  let q := Contact.pack proposed
  let m := if d.forced then zeroJ else d.X*(d.h*q.w+d.q)-d.p
  ⟨d.X,d.Z,d.h,d.q,m,d.polynomial,q,d.forced⟩

noncomputable def W : J := {W}
noncomputable def R : J := {R}

theorem ready : source.ready = true := by decide +kernel

theorem inputs : square (J.zVar interval) = W ∧
    shifted frame (J.zVar interval) (J.point ({b})) = R := by decide +kernel

theorem also (ok : Probe.check (.moving {a} {n} {k} ({b})) frame interval = true) :
    (Sweep.Contact.inspect {label} archive (Contact.pack proposed)).checked {bits} :=
  Bool.and_eq_true_iff.mpr ⟨ready,ok⟩"""
    header = kid+"Header"
    yield header, script(ns,[part, "ProbeSplit", "MovingKeys"],start,["ready","inputs","also"])
    plan_by = list(plan(box, path, value, size))
    ends=[]
    for tag, st, arg, ty, rule in [
        ("F", "Motion.source", "S T W", "Motion.Forward", "advance_forward"),
        ("R", "Motion.displaced", "T W R", "Motion.Reverse", "advance_reverse")]:
        conditions = [v for v in plan_by if v[0] == tag]
        imp=header
        for j in range(0, len(conditions), group):
            src = []
            names = []
            for _, l, h, v in conditions[j:j+group]:
                name = f"step{tag}{h}"
                cert = f"step{tag}{l}" if l else "(Eq.refl _)"
                data = tag+str(h)
                src.append(f"""noncomputable def {data} : {ty} :=
  {literal(v)}

theorem {name} : {st} {arg} {h} = {data} :=
  Motion.{rule} (i := {l}) (n := {h-l}) {cert}
    ({ty}.fromKey (by decide +kernel))""")
                names.append(name)
            now = kid+tag+str(j//group)
            yield now,script(ns,[imp],"\n\n".join(src),names)
            imp=now
        ends.append(imp)
    final=f"""theorem computed :
    Motion.verdict frame (J.zVar interval) {a} {n} {k} ({b}) F{n} R{k} = true :=
  by decide +kernel

theorem checked :
    (Sweep.Contact.inspect {label} archive (Contact.pack proposed)).checked {bits} := by
  apply also
  refine Motion.probe (v := F{n}) (j := R{k}) ?_ ?_ computed
  · change Motion.source (square source.X) (square source.Z) (square (J.zVar interval)) {n} = F{n}
    rw [link.1,link.2.1,inputs.1]
    exact stepF{n}
  change Motion.displaced (square source.Z) (square (J.zVar interval))
      (shifted frame (J.zVar interval) (J.point ({b}))) {k} = R{k}
  rw [link.2.1, inputs.1, inputs.2]
  exact stepR{k}"""
    yield kid,script(ns,ends,final,["computed","checked"])
