"""Check the homogeneous boundary rates directly from the pencil intervals."""

# Standard Library
from fractions import Fraction
from itertools import combinations
from math import gcd

# First Party
from geometry import AXES, DIAGONALS, KNIGHTS, cross


def union_length(intervals):
    ordered = sorted(intervals)
    right = ordered[0][0]
    total = 0
    for lo, hi in ordered:
        total += max(0, hi - max(right, lo))
        right = max(right, hi)
    return total


def exact_rate(widths, target, axis_parity):
    """Leading coefficient along a fixed ray, irrespective of bounded shifts."""
    a, e, b, m = widths
    bands = [
        (normal, width, parity)
        for normals, width, parity in (
            (AXES, a, axis_parity),
            (AXES, e, 1 - axis_parity),
            (DIAGONALS, b, 0),
            (KNIGHTS, m, axis_parity),
        )
        for normal in normals
    ]
    q0, c, rho0, scale = (
        (0, a, axis_parity, 2),
        (0, e, 1 - axis_parity, 2),
        (1, b, 0, 6),
        (2, m, axis_parity, 60),
    )[target]
    modulus = 2 * scale
    unions = {}
    for (p, q), width, rho in bands:
        if q == p * q0:
            continue
        f = scale // (q - p * q0)
        assert f * (q - p * q0) == scale
        lo, hi = sorted((f * (-width - p * c), f * (width - p * c)))
        step = 2 * abs(f)
        for residue in range((f * (rho - p * rho0)) % step, modulus, step):
            unions.setdefault(residue, []).append((lo, hi))
    return Fraction(sum(map(union_length, unions.values())), modulus)


def formulas(a, e, b, m):
    d = (max(0, a - 2 * e - m), max(0, a - b - m), max(0, b - 2 * m))
    h, j, k = d
    return d, (
        Fraction(5 * a + 3 * m - h, 2) - j,
        b + 4 * e + 2 * m + h,
        2 * b + e + m + Fraction(b + 2 * m - k, 3) + j,
        Fraction(
            45 * a + 60 * e + 50 * b + 163 * m + 15 * h + 30 * j + 20 * k, 60
        ),
    )


CORNERS = [(1, 0, 0, 0), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 1, 1)]
FACES = [(0, 1, 0, 0), (0, -1, 0, 1), (0, 0, 1, -1), (1, 0, -1, 0)]
GAPS = [(1, -2, 0, -1), (1, 0, -1, -1), (0, 0, 1, -2)]


def dot(v, w):
    return sum(a * b for a, b in zip(v, w))


def normal(v):
    factor = gcd(*v)
    if not factor:
        return None
    if next(n for n in v if n) < 0:
        factor = -factor
    return tuple(n // factor for n in v)


def endpoint_walls(target, parity):
    phases = (parity, 1 - parity, 0, parity)
    q0, scale = ((0, 2), (0, 2), (1, 6), (2, 60))[target]
    ends = {}
    for band, directions in enumerate((AXES, AXES, DIAGONALS, KNIGHTS)):
        for p, q in directions:
            if q == p * q0:
                continue
            f = scale // (q - p * q0)
            for sign in (-1, 1):
                form = tuple(
                    f * (sign * int(i == band) - p * int(i == target))
                    for i in range(4)
                )
                step = 2 * abs(f)
                rho = f * (phases[band] - p * phases[target]) % step
                for sigma in range(rho, 2 * scale, step):
                    ends.setdefault(sigma, set()).add(form)
    walls = set(FACES + GAPS)
    for values in ends.values():
        for u, v in combinations(values, 2):
            w = normal(tuple(a - b for a, b in zip(u, v)))
            signs = [dot(w, c) for c in CORNERS]
            if min(signs) < 0 < max(signs):
                walls.add(w)
    return walls


def cone_vertices(walls):
    found = set()
    for planes in combinations(walls, 3):
        minors = []
        for i in range(4):
            u, v, w = [row[:i] + row[i + 1 :] for row in planes]
            minors.append((-1) ** i * dot(u, cross(v, w)))
        ray = normal(minors)
        if ray:
            a, e, b, m = ray
            if 0 <= e <= m <= b <= a:
                found.add(ray)
    assert set(CORNERS) <= found
    return found


def check_chambers():
    tested = []
    for target in range(4):
        for parity in (0, 1):
            vertices = cone_vertices(endpoint_walls(target, parity))
            for ray in vertices:
                _, rates = formulas(*ray)
                assert exact_rate(ray, target, parity) == rates[target]
            tested.append(len(vertices))
    assert tested == [18, 18, 16, 16, 20, 20, 23, 23]
    print(
        f'All ordered real widths: {sum(tested)} chamber vertex evaluations.'
    )


def check():
    check_chambers()
    count = 0
    for e, m, b, a in combinations(range(1, 17), 4):
        widths = (a, e, b, m)
        d, rates = formulas(*widths)
        for parity in (0, 1):
            direct = tuple(
                exact_rate(widths, target, parity) for target in range(4)
            )
            assert rates == direct, (widths, parity, rates, direct)
        half = a + e + b + 2 * m
        excess = sum(c * (r - half) for c, r in zip((27, 9, 24, 30), rates))
        assert excess == 3 * d[0] + 12 * d[1] + 2 * d[2]
        count += 1
    assert count == 1820
    for widths in ((9, 3, 8, 5), (41, 4, 20, 11)):
        ds, val = formulas(*widths)
        assert val == tuple(exact_rate(widths, i, 1) for i in range(4))
        print(f'Boundary rates at {widths}: {list(map(str, val))}, gaps={ds}')
    print(
        f'Boundary-rate formulas: {count} ordered widths in both parity phases.'
    )


if __name__ == '__main__':
    check()
