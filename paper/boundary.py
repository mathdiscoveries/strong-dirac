"""Verify ordinary boundary intersections for every integer scale in a ray."""

# First Party
from geometry import AXES, DIAGONALS, KNIGHTS


def parameters(family):
    d = int(family == 'B')
    return {
        'a': (9, 7 + 2 * d),
        'e': (3, 2),
        'b': (8, 6 + 2 * d),
        'm': (5, 3 + 2 * d),
    }


def offsets(bands):
    return [
        (normal, bands[name])
        for normals, name in (
            (AXES, 'a'),
            (AXES, 'e'),
            (DIAGONALS, 'b'),
            (KNIGHTS, 'm'),
        )
        for normal in normals
    ]


def feasible(a, b, w, z, den, first):
    """Does |a*s+b| <= den*(w*s+z) with matching parity ever hold?"""
    lower, upper = first, None
    for slope, constant in (
        (den * w - a, den * z - b),
        (den * w + a, den * z + b),
    ):
        if slope == 0 and constant < 0:
            return False
        if slope > 0:
            lower = max(lower, -(constant // slope))
        if slope < 0:
            cap = constant // -slope
            upper = cap if upper is None else min(upper, cap)
    period = 2 * den
    # One complete block is enough once the two inequalities hold.
    stop = lower + period if upper is None else min(upper + 1, lower + period)
    return any(
        ((a - den * w) * s + b - den * z) % period == 0
        for s in range(lower, stop)
    )


def ordinary(left, right, bands, start):
    (p, q), (v, u) = left, right
    det = p[0] * v[1] - p[1] * v[0]
    if not det:
        return False
    sign = 1 if det > 0 else -1
    for (h, k), (w, z) in offsets(bands):
        if (h, k) in (p, v):
            continue
        nr = sign * (h * v[1] - k * v[0])
        ns = sign * (k * p[0] - h * p[1])
        a, b = nr * q[0] + ns * u[0], nr * q[1] + ns * u[1]
        if feasible(a, b, w, z, abs(det), start):
            return False
    return True


def deletion_bound(family, size, start):
    bands = parameters(family)
    rate, const = bands['m']
    target = {'a': AXES, 'e': AXES, 'b': DIAGONALS, 'm': KNIGHTS}
    partners = [
        (normal, (sign * rate, sign * (const - 2)))
        for normal in (KNIGHTS if size == 8 else KNIGHTS[:2])
        for sign in (1, -1)
    ]
    rows = []
    for name, normals in target.items():
        rows.append((name, normals, bands[name][0], bands[name][1]))
    if family == 'B' and size == 8:
        rows.append(('m-4', KNIGHTS, rate, const - 4))
    if size == 4:
        rows.append(('m-2', KNIGHTS[2:], rate, const - 2))
    counts = {}
    for name, normals, a, b in rows:
        counts[name] = min(
            sum(
                ordinary((n, (sg * a, sg * b)), d, bands, start)
                for d in partners
            )
            for n in normals
            for sg in (-1, 1)
        )
    return counts


def check():
    checks = [
        ('B', 8, 1, dict(a=4, e=2, b=4, m=4, **{'m-4': 1})),
        ('B', 4, 1, dict(a=1, e=0, b=1, m=1, **{'m-2': 1})),
        ('A', 8, 2, dict(a=3, e=3, b=3, m=3)),
        ('A', 4, 2, dict(a=1, e=1, b=1, m=1, **{'m-2': 1})),
    ]
    for family, size, start, required in checks:
        counts = deletion_bound(family, size, start)
        assert all(counts[k] >= v for k, v in required.items()), counts
        print(
            f'Every s >= {start}, {family} minus {size}: ordinary partners {counts}'
        )
    # This line pair reaches the other pencil only at an early scale.
    assert feasible(3, -21, 0, 0, 1, 7)
    assert not feasible(3, -21, 0, 0, 1, 8)
    assert not feasible(0, 1, 0, 2, 1, 0)


if __name__ == '__main__':
    check()
