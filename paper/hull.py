"""Independent replay of the residue-class interval hull using Python integers."""

# Standard Library
from dataclasses import dataclass


@dataclass(frozen=True)
class Target:
    name: str
    band: str
    q: int
    scale: int
    parity: int
    bound_rate: int
    bound_start: int
    c_period: int
    t_period: int
    rate: int
    start: int


@dataclass(frozen=True)
class Progression:
    centre: int
    rate: int
    radius: int
    modulus: int
    residue: int


def progressions(target, widths):
    axes = [(1, 0), (0, 1)]
    diagonals = [(1, 1), (1, -1)]
    knights = [(1, 2), (1, -2), (2, 1), (2, -1)]
    groups = (axes, axes, diagonals, knights)
    progs = []
    for normals, rate, start in zip(groups, (18, 6, 16, 10), widths):
        for p, q in normals:
            det = q - p * target.q
            if det == 0:
                continue
            assert target.scale % abs(det) == 0
            f = target.scale // det
            progs.append(
                Progression(
                    -f * p,
                    abs(f) * rate,
                    abs(f) * start,
                    2 * abs(f),
                    f * (start % 2),
                )
            )
    return progs


def active_residues(progs, modulus, c):
    out = {}
    for sigma in range(modulus):
        active = [
            p
            for p in progs
            if (sigma - p.centre * c - p.residue) % p.modulus == 0
        ]
        if active:
            out[sigma] = active
    return out


def count_hull(active, modulus, c, t):
    count = 0
    for sigma, progs in active.items():
        lower = min(p.centre * c - p.rate * t - p.radius for p in progs)
        upper = max(p.centre * c + p.rate * t + p.radius for p in progs)
        count += (upper - sigma) // modulus + (sigma - lower) // modulus + 1
    return count


def step_bound(active, modulus, dc, dt):
    total = 0
    for progs in active.values():
        rise = max(p.centre * dc + p.rate * dt for p in progs)
        fall = max(-p.centre * dc + p.rate * dt for p in progs)
        total += (rise + fall) // modulus
    return total


def certify(target, widths):
    """Return paired cell count and the two worst signed excesses."""
    p, q = target.c_period, target.t_period
    modulus = 2 * target.scale
    assert (
        target.parity in (0, 1)
        and p > 0
        and p % 2 == 0
        and q > 0
        and target.bound_rate > 0
        and target.bound_rate * q % p == 0
    )
    bands = progressions(target, widths)
    assert all(
        (b.centre * p) % modulus == (b.rate * q) % modulus == 0 for b in bands
    )
    changes, starts = [], []
    for c0 in range(target.parity, p, 2):
        active = active_residues(bands, modulus, c0)
        for dc in (0, target.bound_rate * q):
            changes.append(
                step_bound(active, modulus, dc, q) - target.rate * q
            )
        for r in range(q):
            # First t=r mod q for which the cell contains c=c0.
            missing = c0 - (target.bound_rate * r + target.bound_start)
            cycles = max(0, -(-missing // (target.bound_rate * q)))
            t = r + q * cycles
            limit = target.bound_rate * t + target.bound_start
            right = limit - (limit - c0) % p
            assert c0 <= right and right % p == c0
            starts.append(
                max(count_hull(active, modulus, c, t) for c in (c0, right))
                - target.rate * t
                - target.start
            )
    return len(starts), max(starts), max(changes)
