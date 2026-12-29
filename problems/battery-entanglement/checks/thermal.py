"""Thermal battery marginals in the irreducible 2m-generator battery block.

Apply the local symmetries to joint density matrices. Check the battery by
partial trace and the peak by evolution in the original matching units.
"""

from math import atan2, hypot, log, pi, sqrt

import numpy as np
from clock import near, tensor
from cost import Model, require
from states import (
    density,
    dephased,
    entropy,
    majoranas,
    paired,
    relative_entropy,
    setup,
    state,
)


def conjugate(u, rho):
    return u @ rho @ u.conj().T


def projector(a, value):
    vals, vec = np.linalg.eigh(a)
    basis = vec[:, abs(vals - value) < 1e-9]
    require(basis.shape[1] > 0, ("empty eigenspace", value))
    return basis @ basis.conj().T


def bound(r, t):
    t = min(1.0, max(0.0, t))
    return r * t + sqrt((1 - r**2) * t * (1 - t)) if t < r**2 else sqrt(t)


def odd_parameters(r, b):
    # Maximize over s at fixed z, then bisect the z derivative. Check this
    # stationary value against a separate two-dimensional grid below.
    h, lo, hi = sqrt(1 - r**2), 0, 1
    for _ in range(52):
        z = (lo + hi) / 2
        t = b + (1 - b) * z
        gap = t**2 - z**2
        s = min(1.0, r * t * sqrt((t - z**2) / (gap * (t**2 - h**2 * z**2))))
        c = sqrt(1 - s**2)
        root = sqrt(t - (s * t) ** 2 - (c * z) ** 2)
        slope = (1 - b) * (1 - 2 * s**2 * t) - 2 * c**2 * z
        if r * s * (1 - b) + h * slope / (2 * root) > 0:
            lo = z
        else:
            hi = z
    peak = r * s * t + h * root
    x, y = np.linspace(0, 1, 201), np.linspace(0, 1, 201)[:, None]
    u = b + (1 - b) * x
    grid = r * y * u + h * np.sqrt(np.maximum(0, u - (y * u) ** 2 - (1 - y**2) * x**2))
    require(-1e-10 < peak - grid.max() < 1e-4, "odd maximum grid")
    return z, t, s, c, h / root, peak


class Block:
    def __init__(self, m, rng):
        self.m = m
        h, b, g, B, V, signs, K = setup([1] * m, 1.0)
        if m == 5:  # Exercise the opposite auxiliary chirality to m=3.
            g, signs = [-u for u in g], [-u for u in signs]
            V, K = -V, -K
        self.h, self.B, self.V, self.K = h, B, V, K
        self.W, self.A = K @ K, 1j * V @ K
        self.R, self.b, self.g = majoranas(2 * m)[::2], b, g
        self.contrasts = [
            (sum(self.R[:i]) - i * self.R[i]) / sqrt(i * (i + 1)) for i in range(1, m)
        ]
        self.d, self.e = len(h), len(g[0])
        self.I = np.eye(len(B))
        self.H, self.C = sqrt(2 * m) * B, sqrt(m) * V
        self.freq, self.basis = np.linalg.eigh(self.C)
        self.full = projector(self.W, 1)
        self.P = tensor(1j ** (m // 2) * np.linalg.multi_dot(b), np.eye(self.e))
        # Opposite phases ensure P times the auxiliary volume equals prod S_i.
        self.chi = (-1j) ** (m // 2) * np.linalg.multi_dot(g)
        near(
            self.P @ tensor(np.eye(self.d), self.chi),
            np.linalg.multi_dot(signs),
            "volume",
        )
        self.volume = np.linalg.multi_dot(self.R + b)
        self.steps = self.symmetries()
        seed = paired(rng, h, b, g)
        self.sigma = dephased(seed, signs)
        # Exchange energies and reverse one sign in every complete pair.
        aux = np.eye(self.e)
        for u in g[: m - 1 : 2]:
            aux = aux @ u
        self.low = density(tensor(self.contrasts[0], aux) @ seed)
        self.aux = density(state(rng, self.e))

    def symmetries(self):
        # Conjugation by volume times a unit vector reverses only that axis.
        # For odd m the auxiliary admits only even numbers of sign flips.
        m, b, g = self.m, self.b, self.g
        left, right = (b[0], g[0]) if m % 2 else (self.volume, np.linalg.multi_dot(g))
        steps = [[tensor(left @ b[i], right @ g[i])] for i in range(m % 2, m)]
        swaps = []
        for i in range(1, m):
            swap = self.volume @ (self.R[i - 1] - self.R[i]) / sqrt(2)
            # Quarter turns swap the other two axes with one sign change.
            u = (np.eye(self.d) - b[i - 1] @ b[i]) / sqrt(2)
            v = (np.eye(self.e) - g[i - 1] @ g[i]) / sqrt(2)
            swaps.append(tensor(swap @ u, v))
            steps.append(swaps[::-1])
        for step in steps:
            u = step[0]
            for a in (self.B, self.V):
                near(conjugate(u, a), a, "local symmetry")
        return steps

    def twirl(self, rho):
        # After sign averaging, insert each new index in every position.
        for step in self.steps:
            term = total = rho
            for u in step:
                term = conjugate(u, term)
                total = total + term
            rho = total / (1 + len(step))
        return rho

    def sector_twirl(self, rho):
        # A Clifford word commuting with every b_i b_j uses all b_i or
        # none. To commute with B, its number of other axes must be even
        # after excluding B itself. Average over generators of these words.
        d = self.contrasts[0]
        volume = tensor(d, np.eye(self.e)) @ self.P if self.m % 2 else self.P
        axes = [self.B, volume]
        axes += [tensor(d @ x, np.eye(self.e)) for x in self.contrasts[1:]]
        # The simultaneous local sign flips then kill nonempty even words.
        axes += [tensor(1j * d @ b, g) for b, g in zip(self.b, self.g)]
        for u in axes:
            near(conjugate(u, self.W), self.W, "sector symmetry")
            rho = (rho + conjugate(u, rho)) / 2
        return rho

    def thermal(self, r):
        return (np.eye(self.d) - r * self.h) / self.d

    def check(self, rho, r, diagonal=False):
        near(np.trace(rho), 1, "normalization")
        near(rho, rho.conj().T, "Hermiticity")
        require(np.linalg.eigvalsh(rho)[0] > -1e-10, "positivity")
        reduced = rho.reshape(self.d, self.e, self.d, self.e).trace(axis1=1, axis2=3)
        near(reduced, self.thermal(r), "thermal partial trace")
        if diagonal:
            near(self.B @ rho, rho @ self.B, "energy blocks")
        k, a, t = (np.vdot(rho, op).real for op in (self.K, self.A, self.W))
        peak = hypot(k, a)
        require(peak <= bound(r, t) + 1e-9, "coherent upper bound")
        time = (atan2(-a, -k) % (2 * pi)) / (2 * sqrt(self.m))
        u = (self.basis * np.exp(-1j * time * self.freq)) @ self.basis.conj().T
        power = 1j * (self.C @ self.H - self.H @ self.C)
        near(np.trace(power @ conjugate(u, rho)), 2 * sqrt(2) * self.m * peak, "power")
        return peak

    def incoherent(self):
        m = self.m
        model = Model([1] * m)
        floor, least = float(model.floor), (m % 2) / m**2
        sigma, low = self.sector_twirl(self.sigma), self.sector_twirl(self.low)
        near(self.W @ low, least * low, "minimum product shell")
        near(np.vdot(sigma, self.W), floor, "separable maximum")
        vals, vec = np.linalg.eigh(self.W)
        for r in (0, 0.37, 1):
            p = (1 + r) / 2
            product = tensor(self.thermal(r), self.aux)
            near(self.check(product, r, True), r / m, "product peak")
            reference = p * sigma + (1 - p) * low
            for w in (floor, (1 + floor) / 2, 1):
                result = model.at(w)
                if w == 1:
                    ground = self.full @ sigma
                else:
                    ground = (vec * np.exp(result.tilt * vals)) @ vec.conj().T @ sigma
                rho = p * ground / np.trace(ground) + (1 - p) * low
                x = self.check(rho, r, True)
                near(x, p * w - (1 - p) * least, "incoherent peak")
                near(
                    relative_entropy(rho, reference), p * result.upper * log(2), "cost"
                )

    def even_endpoint(self):
        # Resolve both peak directions by the local involution R = B P.
        # Trace every matrix unit in the resulting subspace, including
        # cross terms between different multiplicity vectors.
        R = self.B @ self.P
        for r in (0, 0.37, 1):
            p = (1 + r) / 2
            for sign in (-1, 1):
                axis = sign * sqrt(1 - r**2) * self.K - r * self.B
                q = self.full @ (self.I + axis) / 2
                near(self.check(q / np.trace(q), r), 1, "perfect peak")
                for e in (-1, 1):
                    sector = q @ (self.I + e * R) / 2
                    vals, vec = np.linalg.eigh(sector)
                    v = vec[:, vals > 0.5]
                    near(v @ v.conj().T, sector, "local projection")
                    count = self.d // (2 * self.e)
                    v = v.reshape(self.d, self.e, count)
                    partial = np.einsum("iak,ibl->kalb", v, v.conj())
                    spin = (np.eye(self.e) - e * r * self.chi) / self.e
                    near(
                        partial.reshape(count * self.e, -1),
                        tensor(np.eye(count), spin),
                        "spinor marginal",
                    )
                    near(
                        entropy(np.linalg.eigvalsh(partial[0, :, 0, :])),
                        log(self.e / 2) + entropy([p, 1 - p]),
                        "endpoint entropy",
                    )

    def odd_endpoint(self):
        b, B, K = 1 - 2 / self.m, self.B, self.K
        P = self.chi[0, 0] * self.P
        Q = K @ P
        sectors = [(1, projector(Q, 1)), (-b, projector(Q, -b))]
        for r in (0, 0.17, 0.53, 0.9):
            z, t, s, c, scale, peak = odd_parameters(r, b)
            rho = np.zeros_like(B)
            for q, proj in sectors:
                prob = (b + z) / (1 + b) if q == 1 else (1 - z) / (1 + b)
                # Center only the B and P coordinates. The third axis is
                # absent at q=1 and has no prescribed marginal mean.
                w = np.array([r, 0, 0]) + scale * np.array(
                    [s * (q**2 - t), c * (q - z), s * abs(q) * sqrt(1 - q**2)]
                )
                near(w @ w, 1, "unit direction on each odd sector")
                axis = w[0] * B + w[1] * P
                if q != 1:
                    axis += w[2] * (self.A - q**2 * B) / (abs(q) * sqrt(1 - q**2))
                rho += prob * proj @ (self.I - axis) / np.trace(proj)
            near(np.vdot(rho, Q), z, "sector mean")
            near(np.vdot(rho, self.W), t, "sector second moment")
            near(self.check(self.twirl(rho), r), peak, "odd thermal maximum")

        # At r=0 a single sign error admits a rank-halving superposition.
        # Test both Schmidt spectra and the twirled comparison state.
        plus = np.linalg.eigh(K)[1][:, -1]
        op = tensor(self.b[0] + 1j * self.b[1], np.eye(self.e))
        error = B @ op @ plus / sqrt(2)
        sigma = np.zeros_like(B)
        for v, value, rank in ((plus, 1, self.e), (error, b, self.e // 2)):
            near(K @ v, value * v, "odd branch eigenvalue")
            u, singular, vh = np.linalg.svd(
                v.reshape(self.d, self.e), full_matrices=False
            )
            near(
                singular**2,
                np.r_[np.ones(rank) / rank, np.zeros(self.e - rank)],
                "Schmidt spectrum",
            )
            for i in range(rank):
                sigma += density(tensor(u[:, i], vh[i])) / (2 * rank)
        rho = self.twirl((density(plus) + density(error)) / 2)
        near(self.check(rho, 0), 1 - 1 / self.m, "odd infinite-temperature peak")
        near(
            relative_entropy(rho, self.twirl(sigma)),
            log(self.e) - log(2) / 2,
            "odd endpoint cost",
        )

    def coherent(self):
        m, B, K, W, A = self.m, self.B, self.K, self.W, self.A
        # Reflect the m-1 orthogonal contrasts of the R_i about the B axis.
        u = np.eye(self.d)
        for contrast in self.contrasts:
            u = u @ self.volume @ contrast
        flip = tensor(u, np.eye(self.e))
        near(conjugate(flip, K), K, "reflection fixes K")
        near(conjugate(flip, A - B @ W), B @ W - A, "reflection reverses coherence")
        if m % 2:
            chirality = self.chi[0, 0]
            near(self.chi, chirality * np.eye(self.e), "single auxiliary type")
            near(K @ self.full, chirality * self.P @ self.full, "odd obstruction")
            near(A @ self.full, B @ self.full, "full shell")
            for r in (0, 0.37, 1):
                rho = self.full @ (self.I - r * B)
                near(self.check(rho / np.trace(rho), r, True), r, "odd full shell peak")

        # m=5 has two adjacent interior shells. At m=4 the paired walk
        # misses the interior, so use its whole ground eigenspace instead.
        shells = {3: (1 / 3,), 4: (1 / 2,), 5: (1 / 5, 3 / 5)}[m]
        y = shells[0]
        seeds = []
        for z in shells:
            proj = projector(W, z**2)
            source = self.sigma if m % 2 else self.I - B
            seed = conjugate(proj, source)
            seed = seed / np.trace(seed)
            X = K / z
            Z = (A - z**2 * B) / (z * sqrt(1 - z**2))
            if m % 2:
                parity = (-1) ** round(m * (1 - z) / 2)
                near(X @ proj, parity * chirality * self.P @ proj, "shell orientation")
            seeds.append((z, (seed + conjugate(flip, seed)) / 2, X, Z))
        for r in (0, y / 2, y, 0.76, 1):
            s, p = sqrt(1 - r**2), (1 + r) / 2
            alpha = sqrt(1 - (r / y) ** 2) / s if y > r else 0
            beta = sqrt(1 - alpha**2)
            states = []
            for z, seed, X, Z in seeds:
                op = sqrt(p) * self.I - sqrt(1 - p) * (alpha * X + beta * Z)
                rho = self.twirl(conjugate(op, seed))
                near(np.vdot(rho, K), -s * alpha * z, "cosine component")
                near(
                    np.vdot(rho, A),
                    -r * z**2 - s * beta * z * sqrt(1 - z**2),
                    "sine component",
                )
                if m % 2:
                    near(np.vdot(rho, 1j * B @ self.P), 0, "reflected component")
                    near(
                        abs(np.vdot(rho, self.P)), s * alpha, "single-shell obstruction"
                    )
                states.append(rho)
            # One odd shell cannot restore the marginal if alpha is nonzero.
            if m == 3 and alpha:
                continue
            rho = sum(states) / len(states)
            peak = self.check(rho, r)
            if len(states) == 1:
                near(peak, bound(r, y**2), "sharp Gram bound")
            else:
                require(peak >= bound(r, y**2) - 1e-9, "adjacent-shell target")
            if r < 1:
                pinched = (rho + B @ rho @ B) / 2
                require(self.check(pinched, r, True) < peak - 1e-6, "coherence control")


if __name__ == "__main__":
    rng = np.random.default_rng(91872)
    for m in range(2, 6):
        block = Block(m, rng)
        block.incoherent()
        if m % 2 == 0:
            block.even_endpoint()
        else:
            block.odd_endpoint()
        if m > 2:
            block.coherent()
        print(f"m={m} dimension={len(block.B)} thermal marginal and power verified")
