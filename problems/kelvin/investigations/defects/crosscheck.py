"""Optional floating-point comparison on all 108 cubes without symmetry reduction."""

import json
from pathlib import Path

import numpy as np
from scipy.spatial import ConvexHull, HalfspaceIntersection

from certify import DEN, flux, name
from cubes import SCALE, cones, cube_matchings, geometry, orbit


def independent_clipping(m):
    sites = np.array(m, dtype=float) / 2
    weights = np.where((sites == 0.5).any(axis=1), 0.0, 0.00992105)
    bounds = np.vstack((np.eye(3), -np.eye(3)))
    rhs = np.r_[np.ones(3), np.zeros(3)]
    area = 0.0
    volumes = []
    for i, x in enumerate(sites):
        d = sites - x
        keep = np.arange(len(sites)) != i
        offsets = np.linalg.norm(sites, axis=1) ** 2 - x @ x + weights[i] - weights
        system = np.column_stack(
            (np.vstack((bounds, 2 * d[keep])), -np.r_[rhs, offsets[keep]])
        )
        points = HalfspaceIntersection(system, (7 * x + 0.5) / 8).intersections
        hull = ConvexHull(points)
        volumes.append(hull.volume)
        a, b, c = points[hull.simplices].transpose(1, 0, 2)
        # Exclude faces through a site on the boundary of the unit cube.
        # The normal seams and internal walls remain.
        keep = np.abs(hull.equations[:, :3] @ x + hull.equations[:, 3]) > 1e-9
        area += np.linalg.norm(np.cross(b - a, c - a), axis=1)[keep].sum() / 2
    return sorted(volumes), area


def check_interfaces(X, P, record):
    """Check both equal and different labels on every auxiliary facet."""
    level, field = record
    _, _, interior = cones(X, P, level)
    q = np.concatenate([np.asarray(field) / DEN, np.zeros((len(field), 1, 3))], axis=1)
    for t, u, a in interior:
        v = np.array(a, float)
        weights = q[t] @ v
        costs = weights[:, None] - (q[u] @ v)[None, :]
        costs += np.linalg.norm(v) * (1 - np.eye(len(weights)))
        assert abs(np.diag(costs).min() - costs.min()) < 2e-14
    bad = json.loads(json.dumps(record))
    bad[1][0][0][0] = DEN + 1
    try:
        flux(X, P, bad)
    except AssertionError:
        return len(interior)
    raise ArithmeticError("Damaged vector accepted")


def main():
    data = json.loads(Path(__file__).with_name("fluxes.json").read_text())
    seen = set()
    volume_error = area_error = 0.0
    interfaces = 0
    for m in cube_matchings():
        normalized = min(orbit(m))
        X, V, P, total = geometry(normalized)
        vols, area = independent_clipping(m)
        volume_error = max(
            volume_error, np.max(np.abs(np.array(vols) - sorted(map(float, V))))
        )
        area_error = max(area_error, abs(area - total / SCALE))
        if normalized not in seen:
            interfaces += check_interfaces(X, P, data[name(normalized)])
            seen.add(normalized)
    assert interfaces == 748 and len(seen) == 10
    assert volume_error < 1e-12 and area_error < 1e-10
    print("Maximum volume and flat-area discrepancies", volume_error, area_error)
    print("Internal facets tested", interfaces, "damaged records rejected", len(seen))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
