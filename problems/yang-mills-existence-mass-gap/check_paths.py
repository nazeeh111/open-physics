"""Check the sparse link choices by enumerating every touching Wilson plaquette."""
from itertools import product


def check_exclusion(selected, side):
    for base, axis in selected:
        for other in range(4):
            if other == axis:
                continue
            for offset in (0, -1):
                corner = list(base)
                corner[other] = (corner[other] + offset) % side
                opposite_axis, opposite_other = corner.copy(), corner.copy()
                opposite_axis[axis] = (corner[axis] + 1) % side
                opposite_other[other] = (corner[other] + 1) % side
                face = {(tuple(corner), axis), (tuple(corner), other),
                        (tuple(opposite_axis), other), (tuple(opposite_other), axis)}
                assert len(face & selected) == 1


def coarse_grid(n, coarse_side):
    side = n * coarse_side
    chosen = set()
    for x in product(range(0, side, n), repeat=4):
        for i in range(4):
            for step in range(1, n - 1):
                point = list(x)
                point[i] += step
                chosen.add((tuple(point), i))
    assert len(chosen) == 4 * coarse_side**4 * (n - 2)
    check_exclusion(chosen, side)
    print(f"Coarse grid, stride {n}, torus side {side}: {len(chosen)} links.")


def parallel_slab(side):
    chosen = {(x, 0) for x in product(range(side), repeat=4)
              if x[0] < side - 1 and sum(x) % 2 == 0}
    check_exclusion(chosen, side)
    for y in product(range(side), repeat=3):
        assert sum(((s, *y), 0) in chosen for s in range(side - 1)) >= (side - 1) // 2
    print(f"All {side**3} parallel paths checked on side {side}.")


def shifted_walls(n, period):
    for shift in product(range(1, period), repeat=3):
        for axis in range(3):
            valid = []
            for s in range(1, n - 1):
                if s % period != shift[axis] and (s + 1) % period != shift[axis]:
                    valid.append(s)
            assert len(valid) >= n * (period - 2) // period - 2
    print(f"Wall-avoiding pivots checked for period {period} and path length {n}.")


if __name__ == "__main__":
    for n in (3, 4, 5):
        coarse_grid(n, 3)
    for side in (4, 6, 8):
        parallel_slab(side)
    for period in (4, 5, 6):
        shifted_walls(2 * period, period)
