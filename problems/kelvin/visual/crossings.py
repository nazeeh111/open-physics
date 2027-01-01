"""Regenerate visual/crossings.json from the two certified quadratic partitions.

Run python3 -B visual/crossings.py.  The atlas uses the same rational volume
repair as certify.py.  Only the display coordinates are rounded to floats.
"""
from base64 import b64encode
from collections import Counter
from fractions import Fraction
from pathlib import Path
from struct import pack
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / 'investigations' / 'challengers'
sys.path.insert(0, str(SOURCE))
import certify
import second


def model(name, copies):
    doc = json.loads(gzip.decompress((SOURCE / (name + '.json.gz')).read_bytes()))
    result = certify.certify(doc)
    assert result['denominator'] == 10**12
    assert result['cells'] * copies == 30
    assert {k: v * copies for k, v in result['types'].items()} == {12: 10, 14: 16, 15: 4}
    assert {k: v * copies for k, v in result['sides'].items()} == {5: 180, 6: 22}
    assert result['hexagons_15_15'] == 2

    # The independent integration is tighter. Keep all displayed endpoints
    # in trillionths, rounded outwards by integer arithmetic before export.
    exact, _ = second.verify(doc)
    assert exact['denominator'] == 10**15
    assert exact['cells'] == result['cells'] and exact['triangles'] == result['triangles']
    bounds = [exact['lower'] // 1000, -(-exact['upper'] // 1000)]
    assert result['lower'] <= bounds[0] <= bounds[1] <= result['upper']
    D, sites, walls, _ = certify.unpack(doc)
    n = len(sites)
    moves = certify.correction(D, n, *certify.volumes(walls, n))
    scale = (n / D) ** (1 / 3)

    def point(x):
        return [float(v) * scale for v in x]

    mesh = bytearray()
    faces = []
    for k, (i, j, a, b, c, center, ring) in enumerate(doc['faces']):
        faces.append([i, j, [a, b, c], len(ring)])
        axis, move = moves.get(k, (0, Fraction(0)))

        # The records store Lagrange values. In the verifier's doubled
        # coordinates the displacement is move times the center weight.
        def node(x, weight=0):
            q = [2 * v for v in x]
            q[axis] += move * weight
            return point(q)

        for (u, cu, uv), (v, cv, _) in zip(ring, ring[1:] + ring[:1]):
            # studio.js samples the six nodes in this barycentric order.
            for xyz in (node(center, 1), node(cv, Fraction(1, 2)), node(v),
                        node(cu, Fraction(1, 2)), node(uv), node(u)):
                mesh.extend(pack('<3d', *xyz))
    assert len(mesh) == result['triangles'] * 6 * 3 * 8
    periods = [point(certify.mul(v, 2)) for v in doc['periods']]
    # Put the bottom layer and both blue pairs on the near side, using
    # lattice translations only. Repeat ST along its first period.
    degree = Counter(v for i, j, *_ in walls for v in (i, j))
    lifts = [[i, [j, 0, int(x[2] == 0 or degree[i] == 15)]]
             for j in range(copies) for i, x in enumerate(sites)]
    return dict(sites=list(map(point, sites)), L=periods, faces=faces, lifts=lifts,
                mesh64=b64encode(mesh).decode('ascii'), bounds=bounds)


if __name__ == '__main__':
    pair = dict(parallel=model('ST', 2), crossed=model('cross-1-1', 1))
    assert pair['crossed']['bounds'][1] < pair['parallel']['bounds'][0]
    (HERE / 'crossings.json').write_text(json.dumps(pair, separators=(',', ':')))
