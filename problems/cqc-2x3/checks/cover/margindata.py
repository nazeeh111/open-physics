"""Produce the companion Lean proofs at the shifted corners in Section 8."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from coverdata import rectangles
from domain import M, need, sweep
from margin import certify


def choice(edge, low):
    def exponent(a, m):
        return ((m+a)//(m-a)).bit_length()-1
    x, z = F(edge,M), F(low,M)
    for j in range(8,12):
        if not certify(x,z,F(1,10**j)):
            continue
        m = 10**(11-j)
        a, b = edge*1000-2*m, low*1000-2*m
        r = isqrt((a*a+b*b)*10**14)
        u, v = exponent(a,10**11), exponent(b,10**11)
        k = exponent(r,10**18)
        return f"⟨{m}, ⟨{r}, {u}, {v}, {k}⟩⟩"
    raise ValueError("unverified margin")


def source():
    rows = [choice(e,a) for a,b,e,method in sweep(rectangles()) if e < b]
    need(len(rows)==129,"corner count")
    header = """import CQC.CoverData
import CQC.CoverMargin

/-! Supplement to the geometric calculation. The kernel checks each
shift size, displaced corner, lower root and logarithmic enclosure. -/
namespace CQC.Cover.Margin
open CQC.Cover.Geometry

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def offsets : List Step := [
  """
    end = """]

theorem shifted_checked : certify strips offsets = true := by
  decide +kernel

theorem right_margin : ∀ s ∈ strips, s.high ≤ s.edge ∨ margin (coord s.edge) (coord s.low) :=
  certify_sound strips offsets shifted_checked

end CQC.Cover.Margin
"""
    return header + ",\n  ".join(rows) + end


if __name__ == "__main__":
    need(len(sys.argv)==1,"use without arguments")
    sys.stdout.write(source())
