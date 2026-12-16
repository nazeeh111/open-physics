# Independent check of the circular segment comparison

The proposal work/infrared-resume/sector-cap.md had SHA-256 bd4176be2a81afcd61d292548f2063783fe809fdb5fcb1f207d76dfd87c05450. Packet 32322f3a3e405a918f4a9ca9f3e9c365045d5150c83e68e13d62e91e79739748 verified current. The operator and harmonic-measure steps pass as conditional arguments. The weighted-envelope extension discussed after the packet is outside this version.

## Operator issues

For a closed densely defined symmetric realization Y and P=1_{[0,K]}(|Y|), the bounded operator A=(YP)* satisfies AA*=|Y|²P. This is bounded by K² and belongs to the local algebra by the assumed local spectral projections. There is no use of locality of A itself. For bounded-energy ψ in dom Y, symmetry gives Aψ=P Yψ, converging in norm to Yψ. Choosing one sufficiently large K only after fixing ψ yields the stated per-band estimates and positive low-energy norm. The cost of ω(AA*) is at most ‖YΩ‖² by the form inequality. It does not include a norm factor K². The compact time orbit integral is a strong average of bounded operators in the enlarged local algebra. For ξ in the low spectral subspace of B, the estimate |⟨ξ,U_x Aψ⟩|²≤⟨ξ,U_x AA* U_x* ξ⟩ follows from ordinary Hilbert-space Cauchy–Schwarz, even if the matrix elements are complex.

## Circular segment

A separate direct calculation uses w=(r+z)/(r−z). Write θ=arctan(r/h). This maps the chord to the positive ray and the upper arc to the ray of angle π−θ, as is seen at z=i(h+√(h²+r²)). The center ih maps to angle π−2θ with modulus one. The power π/(π−θ) straightens the wedge, so the chord mass is exactly θ/(π−θ), strictly greater than the lower bound θ/π, with no atoms at the endpoints. The upper estimates in the note also follow by comparison with the upper half-plane on the chord and the full disk on the arc. For the chord, integrate the square against a density bounded above by 1/(πh). Dividing by its mass preserves a bound C exp(−L) since θ≥c r/h here. Jensen therefore bounds the chord log integral by −c(r/h)L. For zeros one may use log(|u|²+ε) and let ε decrease, or the stated subharmonic truncation.

On the upper arc the height ratio is (cos θ−cos v)/cos θ for θ≤v≤π. The half-sum and half-difference sine formula gives a uniform lower bound c(v−θ)². The logarithmic loss is integrable uniformly in the opening angle. The analytic estimate follows by maximizing (j+1)^n exp(−jy/2) and summing the second half of the damping. The negative chord term is of order −C₁ n for L=C₁ n^{3/2}, r=√n, h=8n, so the upper arc cost and requested heat damping are absorbed. The complement frequency sum obeys
\[
 3\sum_{j\ge2}(j+1)^n e^{-8n(j-1)}
 \le 3\sum_{j\ge2}(3e^{-8})^{j-1}<1/8,
\]
using j+1≤3^{j−1}. Projecting to the lower two bands therefore preserves a large detection probability. The detector bound is invoked only at E R of order √n, where the assumed cubic onset is paid. The final outcome is a comparison of field norms with their vacuum columns, with no Yang–Mills thermal upper bound supplied.

## Controls

Run python3 work/trace-resume/sector_analytic_audit.py, SHA-256 b2adf5d58c1428be8c7a53fa523b594002e6688ff7dd82c726a0c0391be91ff2. The script checks 98 exact harmonic masses for rational opening angles in units of π, distinguishing the disk lower bound from the actual chord mass. It checks the explicit conformal density against the half-plane bound and the arc height lower bound at 19,990 floating-point test locations. The numerical tests are diagnostics in addition to the analytic proof.


## Linked TeX manuscript

I checked work/infrared-resume/sector-cap.tex §§2–3 in current packet 9b261952d491d1792166179f257bd7f602d0ad015bc5da1e9eecb874420622ce at SHA-256 84132c2d2edf278459009ab571cac39d31f9f3ef35e9d00782730ea839a33681. These sections pass. The conformal map in the manuscript is the negative reciprocal of the one used in my independent calculation, with arguments running from θ₀ to π and the center at 2θ₀. The same chord mass follows. The closed symmetric spectral cutoff is used only through AA* in the local algebra, and the bound for P_{2s}v follows as in the note. With the enlarged radius (1+r)/s, the detector assumption is still paid by 1+2s(1+r)/s≤5√n. The support in the smaller unit double cone of radius 1/16 gives a compression error at most 1/8. The repeated Sylvester inverse for j≥2 uses a true spectral gap j−1 in units of s. The integrated derivative controls of the fixed smearing function therefore give both exponential band tails, uniformly in s. This delta assessment concerns the geometry and probe, without auditing the additional all-scale weights.
