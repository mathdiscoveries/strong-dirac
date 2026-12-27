"""The Section 1 Python box of the paper, line for line."""
from fractions import Fraction
def I(b): return range(-b, b + 1, 2)
bands = [(0, 1, 7), (0, 1, 2), (1, 1, 6), (1, -1, 6),
         (1, 2, 3), (1, -2, 3), (2, 1, 3), (2, -1, 3)]
heights = {Fraction(c - 7*p, q) for p, q, b in bands for c in I(b)}
assert len(heights) + 1 == 24
