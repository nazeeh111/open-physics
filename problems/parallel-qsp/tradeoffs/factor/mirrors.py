"""A direct unit-cost test for common, possibly off-center, reflection pairs.

For roots at c+-r of equal squared height h, the squared modulus of their
product at x differs from its value at c by t^4-2(r^2-h)t^2, with t=x-c.
"""


def pairs(model):
    z = model.z
    center = (min(x for x, h in z) + max(x for x, h in z)) / 2
    if abs(center) > 1:
        return None
    locations = {s: i for i, s in enumerate(z)}
    result = []
    for i, (x, h) in enumerate(z):
        if x == center or 2 * ((x - center) ** 2 - h) < (1 + abs(center)) ** 2:
            return None
        j = locations.get((2 * center - x, h))
        if j is None or model.m[i] != model.m[j]:
            return None
        if x < center:
            result.append((i, j))
    return sorted(result, key=lambda ij: z[ij[0]])


def common_peak(model, rows):
    groups = pairs(model)
    return groups is not None and all(row[i] == row[j] for i, j in groups for row in rows)
