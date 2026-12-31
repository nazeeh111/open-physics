"""Exact consistency checks for investigations/ward.md. Standard library only.

Use --source PATH_TO_NOVEMBER_LEAN to verify the named source dependencies
against that tree. This is a read-only source check, not an upstream Lean build.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import re


def indicators(i, j):
    return int(i == j)


def flux_checks():
    # The distributional derivative in (19) evaluated on an affine vector field.
    for i, j in product(range(4), repeat=2):
        for u in range(4):
            for v in range(u+1, 4):
                def twoform(a, b):
                    return indicators(a, u)*indicators(b, v) - indicators(a, v)*indicators(b, u)
                value = sum(indicators(i, b)*twoform(b, j)
                            - indicators(j, b)*twoform(b, i) for b in range(4))
                assert value == 2*twoform(i, j)
    pairs = [(i, j) for i in range(4) for j in range(i+1, 4)]
    surviving = []
    for i, first in enumerate(pairs):
        for second in pairs[i:]:
            if all(sign[first[0]] * sign[first[1]] * sign[second[0]] * sign[second[1]]
                   == sign[0] * sign[1] for sign in product((-1, 1), repeat=4)):
                surviving.append((first, second))
    assert surviving == [((0, 2), (1, 2)), ((0, 3), (1, 3))]
    print("two curvature legs have dilation weight four and two signed-axis contractions survive")


def shell_checks():
    # Evaluate polynomials on a unisolvent set. z=|p|^2/sigma in a massive shell.
    # The dropped common factor is |p|/(4*pi^2).
    for z in [F(1, 71), F(1, 4), F(2, 3), F(1), F(2), F(8), F(100)]:
        for spin in (0, 2):
            d = (1, 1, 1+z)

            def covariance(i, j, k, l):
                scalar = F(indicators(i, j)*indicators(k, l), 3)
                both = F(indicators(i, k)*indicators(j, l)
                         + indicators(i, l)*indicators(j, k), 2)
                return scalar if spin == 0 else both - scalar

            a = z*z*covariance(2, 2, 2, 2)
            b = -z*sum(covariance(2, 2, j, j) for j in range(3))
            c = sum(covariance(j, j, k, k) for j in range(3) for k in range(3))
            g = z*sum(d[j]*covariance(j, 2, j, 2) for j in range(3))/3
            # The off-diagonal entry is 1/10 of the projected spatial norm
            # after averaging over SO(3), because the traceless dimension is five.
            y = sum(d[i]*d[j]*(covariance(i,j,i,j)-covariance(i,i,j,j)/3)
                    for i in range(3) for j in range(3))/10
            assert 0 <= a <= 3*g and 0 <= -b <= 9*g
            p = a + 9*g - 3*b/2
            s = c + 12*(y-g)
            weight = 1 if spin == 0 else 2
            assert 9*g <= p <= F(45,2)*g
            assert p == weight*(4*z*z/3+5*z/2)
            assert s == weight*(3-4*z/3-16*z*z/15)
            # Integration by parts in E for a density |p| times a polynomial f(z).
            def derivative(f, df):
                return (2+1/z)*f+2*(1+z)*df
            da = 2*a/z
            db = b/z
            dg = (1+2*z)/9 if spin == 0 else (5+4*z)/9
            assert derivative(a, da) == 4*a-b+6*g
            assert derivative(g, dg) == 4*g+(4*a-5*b+c+30*y)/9
            assert derivative(b, db) == 4*b-c
            assert derivative(p, da+9*dg-3*db/2)-8*p == 5*s/2
    # Null polarization, same dropped factor, temporal amplitude one
    a, b, c, g, y = F(1), F(0), F(0), F(1,3), F(1,15)
    assert 6*a == 4*a-b+6*g
    assert 6*g == 4*g+(4*a-5*b+c+30*y)/9
    assert -2*(a+9*g-3*b/2) == F(5,2)*(c+12*(y-g))
    print("massive scalar, spin two and null energies obey all three radial identities")


def heat_polynomial_checks():
    # Exact conjugation by the two heat paddings, for a product of test matrices.
    def matmul(a, b):
        return [[sum(x*y for x,y in zip(row, col)) for col in zip(*b)] for row in a]

    def apply(a, x):
        return [sum(t*s for t,s in zip(row,x)) for row in a]

    def heat(n):
        return [[F(int(i==j), (1+i)**n) for j in range(3)] for i in range(3)]

    letters = [
        [[0,1,-2],[1,3,0],[-2,0,6]],
        [[2,3,-1],[3,0,7],[-1,7,7]],
        [[3,1,3],[1,9,3],[3,3,17]],
        [[1,0,1],[0,4,0],[1,0,5]]
    ]
    unitary = [[0,1,0],[0,0,1],[1,0,0]]
    inverse = list(zip(*unitary))
    wrong = [[0,-1,0],[0,0,1],[1,0,0]]
    failure = False
    for n in range(1,5):
        # n=1,..,4 tests nested left extensions, with a fixed unitary
        # not commuting with the energy generator.
        x = [F(1), F(0), F(0)]
        y = apply(unitary, x)
        for j in range(n):
            a = letters[j]
            x = apply(heat(8), apply(a, x))
            b = matmul(heat(1), matmul(a, heat(1)))
            y = apply(unitary, apply(b, apply(inverse, y)))
            if j+1 < n:
                y = apply(unitary, apply(heat(6), apply(inverse, y)))
        y = apply(unitary, apply(heat(7), apply(inverse, y)))
        assert y == apply(unitary, x)
        failure |= (y != apply(wrong, x))
    assert failure
    print("noncommuting heat words, four left extensions and changed-unitary negative control passed")


def anomaly_checks():
    # Integrated constants in the mass-shell normalization of the paper.
    # beta(k,h) for positive integer k and rational h.
    def beta(k,h):
        ans = 1/h
        for i in range(1,k):
            ans *= i/(h+i)
        return ans

    assert beta(1,F(7,2)) * 5040 / 480 == 3
    assert beta(3,F(3,2)) * 5040 / (4*16*4) == 3
    assert beta(2,F(5,2)) * 5040 / (12*16*4) == F(3,4)
    assert F(1,48) < F(1,40)
    assert F(1,48) + 2*(1-F(5,6))/80 == F(1,40)
    # Constant s^2 total weight gives exact conformal cancellation.
    # Integrating the scalar S kernel written in u=sigma/E^2.
    assert (3*beta(3,F(3,2))-F(4,3)*beta(2,F(5,2))
            -F(16,15)*beta(1,F(7,2))) == 0
    assert (3*beta(4,F(3,2))-F(4,3)*beta(3,F(5,2))
            -F(16,15)*beta(2,F(7,2))) > 0
    assert 5040*beta(3,F(3,2))/8 == 96  # inverse cubic moment (26)
    # Wick expansion of a massless improved scalar at the time axis.
    canonical = F(6**2 + 3*2**2, 2)
    cross = -2*F(1,6)*6*4*(1+4)
    improvement = F(1,36)*2*3*6*20
    assert (canonical, cross, improvement) == (24, -40, 20)
    assert (canonical + cross + improvement)*12/16 == 3
    print("Maxwell axis, trace anomaly and exact anisotropy-cancellation constants passed")


def three_time_checks():
    ratio = (F(1,2**8)-F(1,3**8))/(1-F(1,2**8))
    assert ratio == F(1261,334611)
    assert ratio * (2**8-1) == F(3**8-2**8,3**8)
    c = F(2,3)*(63*ratio-F(665,3**8))
    assert c > 0
    # At t=1, powers including a slowly decaying trace and a gapped-like tail.
    for m in [0,2,4,6,7,9,10,15]:
        def area(a,b):
            return (F(b)**(8-m)-F(a)**(8-m))/(8-m)
        j = ratio*area(1,2) - area(2,3)/3**8
        e = ratio + F(1,3**m) - (1+ratio)*F(1,2**m)
        assert e == (m-8)*j
        if m >= 2:
            assert j >= c*F(1,2**m)
    # Cancellation of trace against orientation, equation (40).
    for a,g,b,y,c0 in product((F(-2),F(5,7)),repeat=5):
        da = 4*a-b+6*g
        dg = 4*g+(4*a-5*b+c0+30*y)/9
        db = 4*b-c0
        dp = da+9*dg-3*db/2
        assert da-8*a+4*a-6*g == -b
        assert 9*(dg-8*g)+36*g-4*a-30*y == c0-5*b
        assert dp-8*(a+9*g-3*b/2)+30*(g-y) == 5*c0/2
    print("arithmetic three-time identities, weighted lower bound and orientation signs passed")


def conformal_checks():
    # Derivative of the infinitesimal spin matrix in (30) with a^a = 1.
    # Tests all symmetric traceless inputs by projecting a symmetric basis.
    metric = (1,-1,-1,-1)
    for a in range(4):
        def domega(d,r,b):
            return 2*(metric[b]*indicators(a,b)*indicators(r,d)
                      -metric[b]*indicators(b,d)*indicators(a,r))
        # Antisymmetry cancels orbital and spin terms acting on field derivatives.
        for d,r,b in product(range(4), repeat=3):
            assert metric[r]*domega(d,r,b) == -metric[b]*domega(d,b,r)
        for i in range(4):
            for j in range(i,4):
                def tensor(r,b):
                    value = (indicators(r,i)*indicators(b,j)
                             +indicators(r,j)*indicators(b,i))
                    return value - F(indicators(i,j)*metric[i]*metric[r]*indicators(r,b),2)
                assert sum(metric[m]*tensor(m,m) for m in range(4)) == 0
                for n in range(4):
                    first = sum(metric[m]*domega(m,r,m)*tensor(r,n)
                                for m,r in product(range(4),repeat=2))
                    second = sum(metric[m]*domega(m,r,n)*tensor(m,r)
                                 for m,r in product(range(4),repeat=2))
                    assert first == -6*tensor(a,n)
                    assert second == -2*tensor(a,n)
                    assert 8*tensor(a,n)+first+second == 0
    # The eleven allowed Laurent exponents have independent ten-jets.
    matrix = [[F(k)**n for k in range(-5,6)] for n in range(11)]
    for i in range(11):
        assert matrix[i][i] != 0
        for j in range(i+1,11):
            q = matrix[j][i]/matrix[i][i]
            matrix[j] = [x-q*y for x,y in zip(matrix[j],matrix[i])]
    print("canonical conformal divergence and rapidity jet rank checks passed")


def source_checks(directory):
    base = Path(directory)
    names = {
        "YangMills/WilsonProof/Construction.lean": [
            "refinementOnPublishedRun", "physicalHierarchy", "theorem matchedRun",
            "vacuumSectors := vacua", "AllRadii.maxwellLimit"],
        "YangMills/WilsonProof/NativeSupport/CorrelationMatching/Construction/PhysicalHierarchy.lean": [
            "V.pupil.last V.pupil.P V.pupil.L V.pupil.phase"],
        "YangMills/WilsonProof/NativeSupport/IssuedBridge/ContinuumVacua.lean": [
            "phaseTheory := OriginalPhaseContours.actor F Q L", "L.baseR"],
        "YM/EveryPhase/Pack.lean": [
            "links (i : F.α.space.X) : Attachment (actors i) (chambers i) (J i)",
            "lemma Almanac.copy"],
        "YM/EveryPhase/Extension.lean": [
            "into_onto (i) : Surjective (L.J i)", "continued_stress (i)"],
        "YM/Next/BOUNDARY/Core.lean": [
            "theorem Attachment.traces", "(b : Sentence S)", "𝓝 (U (F.operators.vector b))",
            "theorem Attachment.projections"],
        "YM/Fields/System.lean": [
            "v::w => F.edits v (evaluates w)", "cyclic : F.domain = Submodule.span ℂ (Set.range F.vector)"],
        "YangMills/WilsonProof/NativeSupport/Solution/OPECoefficients.lean": [
            "theorem publicCoefficientLaws", "read.compMultilinearMap"],
        "YM/Fields/Tall.lean": [
            "rip (z 0-Z) (p+p)", "rip (z 0) p", "B.shot (logD t)", "(i.val+1:ℝ)*t"],
        "YangMills/WilsonProof/PhaseAwards.lean": [
            "have award := YM.EveryPhase.Stress.force L i", "award.commutator"],
        "YangMills/PerturbativeMatching.lean": [
            "singleCluster : Hierarchy.SeparatedPowerLog limit.hierarchy",
            "maxwellLimit : AllRadii.Laws (maxwellReference g) limit.hierarchy scaling measurement.frame",
            "operatorProducts : OPEExpansion reference measurement"],
        "YangMills/PerturbativeMatching/Measurement.lean": [
            "frameEquivariant : ∃ W : T.StressWardLaws", "RelatedByAxes"],
        "MSOrdinaryOPE.lean": [
            "multilinear (n h k", "homogeneousWord", "ExteriorExpansion", "read_valid"],
        "YangMills/PerturbativeMatching/OperatorProducts.lean": [
            "def measuredOPE", "uniformOnCompact"],
        "YangMills/PhysicalOPE/SingleCluster.lean": ["structure SeparatedPowerLog", "remainder"],
    }
    for path, tests in names.items():
        content = (base/path).read_text()
        for clause in tests:
            assert clause in content, (path, clause)
    def beta_source(path):
        content = (base/path).read_text()
        return content[content.index("  let E (i : Fin B.m)"):].split("\n\n")[0]
    assert beta_source("YangMills/LatticeFields.lean") == beta_source("FormalConversion.lean")
    note = Path(__file__).resolve().parent.parent / "investigations/ward.md"
    pointers = set(re.findall(
        r"github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/([^#)]+)#L([0-9]+)-L([0-9]+)",
        note.read_text()))
    assert len(pointers) == 45
    manifest_path = base.parent / "SOURCES.sha256"
    if manifest_path.is_file():
        records = dict(line.split(None,1)[::-1]
                       for line in manifest_path.read_text().splitlines() if line)
        cited = {path for path, _, _ in pointers} | set(names)
        for path in sorted(cited):
            assert records["lean/"+path] == sha256((base/path).read_bytes()).hexdigest(), path
        print(f"{len(cited)} complete cited files match the November source manifest")
    digest = sha256()
    for path, a, b in sorted(pointers):
        rows = (base/path).read_bytes().splitlines(keepends=True)
        assert 0 < int(a) <= int(b) <= len(rows), (path,a,b,len(rows))
        digest.update(b"".join(rows[int(a)-1:int(b)]))
    print(f"{len(pointers)} source ranges, slice digest {digest.hexdigest()}")
    assert digest.hexdigest() == "c1135c09db8894dd6682be7011d4d08d63ce95ecf34dccc1dcb422f1bfed35ac"
    print("Source spelling and locations checked. No Lean build was run by this script.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact assertions")
    parser = ArgumentParser()
    parser.add_argument("--source")
    args = parser.parse_args()
    heat_polynomial_checks()
    shell_checks()
    flux_checks()
    anomaly_checks()
    three_time_checks()
    conformal_checks()
    if args.source:
        source_checks(args.source)
