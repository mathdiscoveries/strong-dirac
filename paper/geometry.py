"""Exact projective incidence in the real affine chart z=1."""

# Standard Library
from fractions import Fraction
from itertools import combinations
from math import gcd


INFINITY = (0, 0, 1)
KNIGHTS = ((1, 2), (1, -2), (2, 1), (2, -1))
MEDIANS = ((1, -1, 0), (1, 2, 0), (2, 1, 0))
AXES = ((1, 0), (0, 1))
DIAGONALS = ((1, 1), (1, -1))


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def primitive(v):
    factor = gcd(*v)
    if not factor:
        raise ValueError('A projective triple must be nonzero')
    if next(x for x in v if x) < 0:
        factor = -factor
    return tuple(x // factor for x in v)


def pencils(normals, offsets):
    # A triple (p,q,-c) denotes px+qy=c; INFINITY denotes z=0.
    return [(p, q, -c) for c in offsets for p, q in normals]


def levels(bound):
    return range(-bound, bound + 1, 2)


def knight(s, family, deleted=0):
    delta = {'A': 0, 'B': 1}[family]
    a, e = 9 * s + 7 + 2 * delta, 3 * s + 2
    b, m = 8 * s + 6 + 2 * delta, 5 * s + 3 + 2 * delta
    arrangement = (
        [INFINITY]
        + pencils(AXES, levels(a))
        + pencils(AXES, levels(e))
        + pencils(DIAGONALS, levels(b))
        + pencils(KNIGHTS, levels(m))
    )
    directions = {0: (), 4: KNIGHTS[:2], 8: KNIGHTS}[deleted]
    drop = set(pencils(directions, (m - 2, 2 - m)))
    return [line for line in arrangement if line not in drop]


def triangular(k, punctured=False, medians=True):
    full = set(range(-k, k + 1))
    diagonal = full - {k - 1, 1 - k} if punctured else full
    axes = diagonal - {1} if punctured else full
    return (
        [INFINITY]
        + list(MEDIANS if medians else ())
        + pencils(AXES, sorted(axes))
        + pencils(((1, 1),), sorted(diagonal))
    )


def vertices(lines):
    """Find each intersection once, with the indices of all incident lines."""
    assert len({primitive(line) for line in lines}) == len(lines)
    incident = {}
    for i, j in combinations(range(len(lines)), 2):
        point = primitive(cross(lines[i], lines[j]))
        incident.setdefault(point, set()).update((i, j))
    assert max(map(len, incident.values())) < len(lines)
    return incident


def counts(lines):
    incident = vertices(lines)
    valences = [0] * len(lines)
    for group in incident.values():
        for i in group:
            valences[i] += 1
    return valences


def fixed_line(lines, selected):
    """Intersection multiplicities on one line, including the point at infinity."""
    return {
        v: len(group)
        for v, group in vertices(lines).items()
        if selected in (lines[i] for i in group)
    }


def top_heights(lines, selected):
    return {
        Fraction(y, z) if z else None: mult
        for (_, y, z), mult in fixed_line(lines, selected).items()
    }


def quadratic_valences(points, a, b):
    """Group by vanishing determinants in Q[alpha], alpha^2=a*alpha+b."""
    zero = (0, 0)

    def product(x, y):
        return (
            x[0] * y[0] + b * x[1] * y[1],
            x[0] * y[1] + x[1] * y[0] + a * x[1] * y[1],
        )

    def wedge(x, y):
        out = []
        for i, j in ((1, 2), (2, 0), (0, 1)):
            first, second = product(x[i], y[j]), product(x[j], y[i])
            out.append((first[0] - second[0], first[1] - second[1]))
        return tuple(out)

    def on(line, point):
        values = [product(r, s) for r, s in zip(line, point)]
        return tuple(map(sum, zip(*values))) == zero

    vals = []
    for i, p in enumerate(points):
        joins = []
        for j, q in enumerate(points):
            if i == j:
                continue
            line = wedge(p, q)
            assert any(r != zero for r in line)
            if not any(on(s, q) for s in joins):
                joins.append(line)
        vals.append(len(joins))
    assert max(vals) > 1
    return vals
