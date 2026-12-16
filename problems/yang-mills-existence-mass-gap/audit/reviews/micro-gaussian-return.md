# Conditional Gaussian and mixed Hodge review

I verified Stack+ packet bd1eec577194ba72ef13e87f3bbdb7c989213320741e60842eff5ab17cdd5aef
at work/trace-resume. I read the local-compression.md proof, with attention
to sections B and C, and the shared project requirements. This is a bounded
independent review by the thermal specialist within the existing team.

No blocking defect found in these sections. The result concerns local
observations on a shrinking physical region and gives no estimate on a dense
family of operators of fixed positive physical extent.

1. A free link has all transverse coordinates strictly interior. Every
   incident plaquette is in the box, including at the normal end rows.
   With fixed slab endpoints the independent Haar variables can be
   disintegrated along the rooted vertical strings by gauge invariance.
   A time-last coordinate tree on the inner cube contains its vertical
   edges, so the loop variables form independent Haar changes conditional
   on the tree, with unit Jacobian for the linear version.
2. The squared chord sum bound suffices after scaling out per-link Haar
   constants. A remaining chord over L⁵ forces energy of order at least
   L⁶. After removing the exponential tail, the product of the normalized
   Gaussian comparison factors costs exp(O(L⁴ log L)), dominated by
   exp(−c L⁵). The restored link error O(r² L¹⁰/√β) gives total action
   error O(L¹⁹ r³/√β) = O(L^(−77/16)) over all faces. Comparing the
   restricted and unrestricted normalizations then preserves relative
   error. The lower bound on the restricted normalization uses the small
   cube and only O(L³) boundary faces.
3. Explain explicitly in the paper why stationarity holds on *all*
   free links before changing representatives. Every variation zero on
   prescribed links can be corrected by a gradient vanishing on the
   boundary so the forest condition holds. This leaves its curl unchanged.
   The boundary gradient subtraction also preserves the inner loops.
   The Dirichlet gauge in the interior and the co-closed tangential
   representative on the boundary give the scalar rows claimed in C.
   At a normal end row, the full divergence at the boundary endpoint
   contributes exactly one copy of that link to dd*. Removing it gives
   the diagonal coefficient of the path Laplacian there.
4. The separated solutions along each tangential direction have mode
   multiplier bounded by one, including any zero mode by linear interpolation.
   The L² extension cost is O(√L), and interior discrete gradient estimates
   give L^(−3) in four dimensions. The loop mean estimate follows from the
   O(r) plaquettes needed for each tree loop and the O(r⁴) count. The
   covariance lower bound follows by a right inverse supported on non-tree
   edges, with curl norm bounded independently of the box. Conjugation
   averaging uses the simultaneous adjoint invariance of the centered
   covariance and removes the degree-one shift in the semisimple case.
   For two good Gaussians, a bounded Mahalanobis norm of the shift suffices
   for the inverse-likelihood moments by the Gaussian moment formula.

I ran python3 work/thermal16/mixed_rows_check.py. All 1,816 free-link rows
on four-dimensional cubes of side 2, 3, 4 and 5 passed a sparse integer
comparison of D*D plus the full gradient-divergence minus the endpoint
normal contribution against the scalar mixed Laplacian. This checks
orientation and boundary signs independently of the abstract proof.
