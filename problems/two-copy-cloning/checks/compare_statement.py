#!/usr/bin/env python3
"""Build a Lean comparison with the exact public 2026 problem definition.

Usage from lean/, after building Cloning and Mathlib.LinearAlgebra.Matrix.PosDef
    python3 -IB ../checks/compare_statement.py SOURCE | lake env lean --stdin

SOURCE is the statement file by @paramshah10 at
https://github.com/paramshah10/open-math-agents/blob/7f3e43b505c61b965373fd7f618570b1bc3ba221/physics/statements/exact-two-copy-quantum-cloning-game.lean

Only the definitions on lines 27 through 113 enter the comparison. The
SHA-256 check precedes decoding. Neither answer declaration is imported.
"""

from hashlib import sha256
from pathlib import Path
import sys

EXPECTED = "9e7bdaf40f4ce773c4486b46635bfadb4fdd6660f1a3368c9486001eafea2510"


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    source = Path(sys.argv[1]).read_bytes()
    if sha256(source).hexdigest() != EXPECTED:
        raise SystemExit("Unexpected statement revision")
    print("import Cloning.Original")
    print("import Mathlib.LinearAlgebra.Matrix.PosDef")
    print("\n".join(source.decode("utf-8").splitlines()[26:113]))
    print(
        """
theorem sameScores : achievableScores = Cloning.Game.attainable := by
  rfl

theorem publicInterval {s : ℝ} (h : Cloning.Root s) :
    (s+4)/16 ∈ achievableScores ∧
    (s+4)/16 ≤ sSup achievableScores ∧
    sSup achievableScores ≤ (11 + Real.sqrt 65)/32 := by
  rw [sameScores]
  exact ⟨Cloning.Circuit.achievable h, Cloning.Game.unrestricted_interval h⟩

#print axioms sameScores
#print axioms publicInterval

end OMA.Physics.exact_two_copy_quantum_cloning_game
"""
    )


if __name__ == "__main__":
    main()
