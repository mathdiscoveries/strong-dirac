"""Exact counts on a fixed knight line along an entire affine parameter ray."""

# Standard Library
from itertools import combinations
from math import gcd, lcm

# First Party
from boundary import offsets, parameters
from geometry import KNIGHTS


def bands_for(family, erased):
    bands = parameters(family)
    removed = KNIGHTS if erased == 8 else KNIGHTS[:2]
    for normal, (v, w) in offsets(bands):
        ends = [((-v, -w), (v, w))]
        if normal in removed:
            # The two end singletons have been left by removing ±(m-2).
            ends = [
                ((-v, -w), (-v, -w)),
                ((-v, 4 - w), (v, w - 4)),
                ((v, w), (v, w)),
            ]
        for lo, hi in ends:
            yield normal, lo, hi


def endpoint_period(family, erased):
    rate = parameters(family)['m'][0]
    period = 2
    for (p, q), lo, hi in bands_for(family, erased):
        if q == 2 * p:
            continue
        f = 60 // (q - 2 * p)
        for slope, _ in (lo, hi):
            period = lcm(period, 120 // gcd(120, f * (slope - p * rate)))
    return period


def cell_intervals(family, erased, start, period):
    """Return affine endpoints in quotient coordinates on x+2y=m."""
    width = parameters(family)['m']
    intervals = {}
    scale, modulus = 60, 120
    for (p, q), lo, hi in bands_for(family, erased):
        d = q - 2 * p
        if not d:
            continue
        assert scale % abs(d) == 0
        f = scale // d

        def endpoint(bound):
            slope, intercept = (bound[i] - p * width[i] for i in (0, 1))
            return f * slope * period, f * (slope * start + intercept)

        lower, upper = endpoint(lo), endpoint(hi)
        if f < 0:
            lower, upper = upper, lower
        assert lower[0] % modulus == upper[0] % modulus == 0
        for sigma in range(lower[1] % (2 * abs(f)), modulus, 2 * abs(f)):
            begin = lower[0] // modulus, -((sigma - lower[1]) // modulus)
            end = upper[0] // modulus, (upper[1] - sigma) // modulus + 1
            intervals.setdefault(sigma, []).append((begin, end))
    return intervals


def ordered_from(cells):
    """Strictly after every nonnegative crossing, the order is permanent."""
    from_row = 0
    for intervals in cells.values():
        endpoints = {end for pair in intervals for end in pair}
        for (a, b), (c, d) in combinations(endpoints, 2):
            if a != c:
                from_row = max(from_row, (d - b) // (a - c) + 1)
    return from_row


def exact_count(cells, row):
    total = 1  # The point at infinity on the selected line.
    for intervals in cells.values():
        values = sorted(
            (a * row + b, c * row + d) for (a, b), (c, d) in intervals
        )
        last = None
        for left, right in values:
            if left >= right:
                continue
            first = left if last is None else max(left, last)
            total += max(0, right - first)
            last = right if last is None else max(right, last)
    return total


def check():
    for family, erased, first, const in [
        ('B', 4, 1, 31),
        ('A', 8, 2, 21),
        ('A', 4, 2, 23),
    ]:
        period = endpoint_period(family, erased)
        assert period == 12
        rows = []
        for start in range(first, first + period):
            cells = cell_intervals(family, erased, start, period)
            stable = ordered_from(cells)
            rows.append(stable)
            for t in range(stable + 2):
                assert (
                    exact_count(cells, t) == 30 * (start + period * t) + const
                )
        print(
            f'Every s >= {first}, {family} minus {erased}: x+2y=m has '
            f'30s+{const} vertices; {len(rows)} residues, '
            f'last stable-order threshold {max(rows)}.'
        )
    assert ordered_from({0: [((6, -4), (0, 9)), ((2, 10), (2, 11))]}) == 4


if __name__ == '__main__':
    check()
