# One temporal interface and the pressure response

I verified the Stack+ packet a11902934312001242d8b20c741232d782d5585706a7cf9cc7e080ebdd811f52 at the workspace root. The source work/channel14/seam.md has SHA-256 bd03334beb53760bcae79567f5ffeab8e5cf3c381d4d4fca3693d49f0985ca02. The transfer compression and exact squared-gradient response pass.

## Compression

In the untransported frame the upper spatial links on the seam are mapped by the temporal gauge field to the lower frame. Since $\chi$ is invariant under the vertex action, integrating that gauge field is exactly the projection on the upper argument of $L$. Expansion of $\|A+B\|^2=2m+2\langle A,B\rangle$ confirms the coefficients $-(\beta+s)m$ and $\beta-s$. In each trace power separate the copies by the unmarked $T^{N-1}$, which carries a projection on both ends. This inserts the missing lower projection. This argument requires at least one unmarked step between records. It makes no commutation assertion for multiplication by the noninvariant external field. Half powers of the unmarked block then give $B$ by cyclicity. Positivity follows from the tensor expansion of the exponential with nonnegative bilinear coefficient and congruence by the two common positive factors, followed by compression. The endpoint bilinear coefficient is zero and the rank-one vector survives projection by strict positivity.

The norm $h$ is positive. Indeed the square is an integral of a strictly positive weight on the two-sheet system. Its lower bound at fixed regulators and bounded precision decays at most exponentially in $\|y\|$ by bounding the observable pointwise. The same upper growth class holds for all derivatives needed from the integral. Thus differentiation against the heat law and Gaussian integration by parts are justified, including endpoint limits. With $\mathscr L=\partial_s+\tfrac12\Delta$ one has $\mathscr LB=0$, since the full likelihood uses $\|A+B\|^2$. Consequently $2h\mathscr Lh=\sum_i\|B_i\|_{\rm HS}^2-\|\nabla h\|^2=h^2 C_s$. The factor one half in $\mathscr L$ accounts for the factor two in the logarithmic pressure difference. At the upper endpoint the rank-one norm is its trace, whose heat integral is $\mathrm{Tr}(T^N)$. At zero the norm is $\sqrt{\mathrm{Tr}(T^{2N})}$.

## Positivity and scope

For directions $i,j$ the matrix
\[
 \frac{\mathrm{Tr}(B_i B_j)}{h^2}
 -\frac{\mathrm{Tr}(B_i B)\mathrm{Tr}(B_j B)}{h^4}
\]
is the matrix of pairwise inner products of the normalized derivatives. It is also the cross covariance of the two seam records at fixed $y$ by differentiating the two insertions separately and then setting the records equal. Its positivity follows from the first representation, even if individual off-diagonal entries have either sign. The expectation uses the tilted measure with density proportional to $h$. Replacing this by the ordinary one-copy record at intermediate precision is unjustified. Partial precisions on different spatial links are allowed if each lies in $[0,\beta]$, retaining the same argument in each variable. This does not prove a general assertion about several independently positioned time seams.

At $s=\beta$ the observation divided by $2\beta$ has mean $(A+B)/2$ and variance $1/(4\beta)$, precisely the ambient heat bridge midpoint. For odd $N$ the projected unit vector squared is the conditional density of the antipodal raw slice given this midpoint. For a strictly positive normalized real vector $\phi$ the squared Hilbert–Schmidt derivative norm of $\phi\otimes\phi$ equals $2\|d\phi\|^2$, one half the Fisher information of $\phi^2$. Therefore at this endpoint the averaged $C_\beta$ is the mutual Fisher information in the bridge coordinate divided by $8\beta^2$. Averaged bridge estimates do not automatically control this single coordinate time. No uniform decay of the intermediate response or physical mass threshold follows here.

## Controls

Run python3 -IB work/trace-resume/seam_pressure_check.py, SHA-256 15ef15ba5c7f078dbc9cda94e9defe80df731a62a43d87de81a8a0ee8879c24a. It checks 27 rational transfer examples with a nontrivial projection, the cyclic compression through four powers, and the complete two-coordinate covariance matrix against direct enumeration. In 24 cases traces of the isolated unprojected and compressed squares differ. The controls test the algebra and do not model the physical pressure.
