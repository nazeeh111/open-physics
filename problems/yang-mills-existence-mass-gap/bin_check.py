"""Check the periodic time-bin and spacetime block geometry in bin-action.md using exact counts."""

from collections import Counter, defaultdict
from itertools import combinations, product


def step(site, axis, side):
    result = list(site)
    result[axis] = (result[axis] + 1) % side
    return tuple(result)


def corners(face, side):
    site, i, j = face
    return (site, step(site, i, side), step(site, j, side), step(step(site, i, side), j, side))


def reflect_site(site, plane, side):
    return ((2 * plane - site[0]) % side, *site[1:])


def check_blocks(side, width, faces, vertices, sites, incident):
    layers = range(side // width)
    cubes = {index: {} for index in product(layers, repeat=4)}
    # Closed-cube membership is determined at vertices, independently of
    # the weight rule for a face lying on one or two transverse walls.
    by_coordinate = {
        value: tuple(k for k in layers if (value - k * width) % side <= width)
        for value in range(side)
    }
    vertex_owners = {
        x: set(product(*(by_coordinate[v] for v in x))) for x in sites
    }
    for face in faces:
        site, i, j = face
        owners = set.intersection(*(vertex_owners[x] for x in vertices[face]))
        shared_axes = sum(site[d] % width == 0 for d in range(4) if d not in (i, j))
        assert len(owners) == 2 ** shared_axes
        quarter_weight = 4 // 2 ** shared_axes
        for owner in owners:
            cubes[owner][face] = quarter_weight
        assert sum(cubes[idx][face] for idx in owners) == 4

    by_vertices = {frozenset(v): face for face, v in vertices.items()}
    for d in range(4):
        # Reflect one coordinate index, leaving all three transverse
        # cube indices fixed. Use unoriented faces of the Wilson action.
        for twice_plane in range(0, 2 * side, width):
            plane = twice_plane // 2
            image = {}
            for x in sites:
                coords = list(x)
                coords[d] = (2 * plane - coords[d]) % side
                image[x] = tuple(coords)
            face_image = {
                face: by_vertices[frozenset(image[x] for x in verts)]
                for face, verts in vertices.items()
            }
            for index, weights in cubes.items():
                reflected_layer = (twice_plane // width - 1 - index[d]) % len(layers)
                target_index = index[:d] + (reflected_layer,) + index[d+1:]
                target = cubes[target_index]
                assert len(target) == len(weights)
                assert all(target.get(face_image[f]) == w for f, w in weights.items())

    counts = Counter()
    used_faces = set()
    for site in sites:
        if not all(s % 2 == 1 for s in site[1:]):
            continue
        owner = tuple(v // width for v in site)
        staples = incident[site]
        assert len(staples) == 6 and all(cubes[owner].get(f) == 4 for f in staples)
        assert used_faces.isdisjoint(staples)
        used_faces.update(staples)
        counts[owner] += 1
    assert set(counts) == set(cubes) and all(n == width**4 // 8 for n in counts.values())
    assert len(used_faces) == 6 * sum(counts.values())
    return len(cubes), sum(counts.values())


def check_torus(side, width):
    assert width >= 2 and width % 2 == 0 and side % width == 0 and width <= side // 2
    sites = list(product(range(side), repeat=4))
    planes = list(combinations(range(4), 2))
    faces = [(site, i, j) for site in sites for i, j in planes]
    vertices = {face: corners(face, side) for face in faces}
    by_vertices = {frozenset(points): face for face, points in vertices.items()}
    assert len(by_vertices) == 6 * side**4

    # Store twice each action weight, so all checks use integer arithmetic.
    bins = []
    for start in range(0, side, width):
        weights = {}
        for face in faces:
            site, i, _ = face
            offset = (site[0] - start) % side
            if i == 0:
                weight = 2 if offset < width else 0
            else:
                weight = 1 if offset in (0, width) else 2 if 0 < offset < width else 0
            if weight:
                weights[face] = weight
        bins.append(weights)
    total = Counter()
    for weights in bins:
        total.update(weights)
    assert set(total) == set(faces) and all(weight == 2 for weight in total.values())

    # Reflect actual corner sets. Midpoint reflections include reflection
    # about each bin's own midpoint and every exchange of distinct bins.
    for j, original in enumerate(bins):
        for k, target in enumerate(bins):
            plane = (j + k + 1) * width // 2
            reflected = {
                by_vertices[frozenset(reflect_site(x, plane, side) for x in vertices[f])]: w
                for f, w in original.items()
            }
            assert reflected == target
            if j != k:
                times = {x[0] for f in original for x in vertices[f]}
                offsets = {(t - plane) % side for t in times}
                assert all(t <= side // 2 for t in offsets) or all(
                    t == 0 or t >= side // 2 for t in offsets
                )

    # Enumerate the two positive time links of each temporal face by their
    # basepoints. The six incident faces are exactly the six staple terms.
    incident = defaultdict(set)
    for face in faces:
        site, i, j = face
        if i == 0:
            incident[site].add(face)
            incident[step(site, j, side)].add(face)
    independent_count = 0
    for j, weights in enumerate(bins):
        selected = [x for x in sites if j * width <= x[0] < (j + 1) * width and sum(x[1:]) % 2 == 0]
        assert len(selected) == width * side**3 // 2
        seen = set()
        for link in selected:
            staples = incident[link]
            assert len(staples) == 6
            assert all(weights.get(face, 0) == 2 for face in staples)
            assert seen.isdisjoint(staples)
            seen.update(staples)
        independent_count += len(selected)

    # Deleting the sites that touch a wall preserves the disjointness above.
    # Check the retention probability for every even site and every spacing.
    even_sites = [x for x in product(range(side), repeat=3) if sum(x) % 2 == 0]
    for spacing in range(3, side + 1):
        if side % spacing:
            continue
        shifts = list(product(range(spacing), repeat=3))
        for site in even_sites:
            retained = sum(
                all((v - s) % spacing for v, s in zip(site, shift)) for shift in shifts
            )
            assert retained == (spacing - 1) ** 3

    cube_count, cube_pivots = check_blocks(side, width, faces, vertices, sites, incident)
    return len(bins), len(faces), independent_count, cube_count, cube_pivots


if __name__ == "__main__":
    for length in (4, 8):
        for width in range(2, length // 2 + 1, 2):
            if length % width == 0:
                count, faces, links, cubes, pivots = check_torus(length, width)
                print(f"L={length}, w={width}: {count} bins, {faces} faces, "
                      f"{links} bin pivots, {cubes} spacetime cubes, {pivots} cube pivots passed")
