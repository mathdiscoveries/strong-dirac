# Planar Point Sets with at Most `⌊n/2⌋` Lines Through Every Point (`n ≥ 8`) and an Infinite Refutation of Grünbaum (2010)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490769.svg)](https://doi.org/10.5281/zenodo.24490769)

Companion paper, verification archive, and prior-work search logs: https://mathdiscoveries.org/results/few-lines-through-every-point.

Main results: 7 of 7 in pure-kernel Lean 4 (100%, all 7 compared in Palomar; 0 certificate-only, 0 written-only; Conjecture 8 open and not counted). Abstract claims: 6 of 6 in pure-kernel Lean 4 (100%).

Unconditional Lean 4 (`v4.35.0`) + Mathlib formalization in the Euclidean plane
$\mathbb{R}^2$ and projective plane $\mathbb{R}\mathbb{P}^2$ comparing all 7
main results of the companion paper together with the 6 earlier v2 Euclidean
comparison statements (14 compared theorems in `Challenge.lean` / `Solution.lean`):

1. **Theorem 1 (`thm_half`):** Every $n \ge 8$ admits a non-collinear $n$-point
   set in $\mathbb{R}^2$ with every point on at most $\lfloor n/2 \rfloor$
   connecting lines (self-contained across all 12 residue classes modulo 12,
   proving again the bound of Stefan Felsner's infinite $n = 12k + 7$ family
   (Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004, p. 86) with
   coordinates reconstructed from the accounts of Grünbaum 2010, pp. 4–5, and
   Lund–Purdy–Smith 2014, §2, and adding an explicit 8-deletion punctured
   triangular grid $S_K$ for $n = 12j + 11$, $j \ge 2$, attaining exact
   rational maximum $6j + 5$).
2. **Theorem 2 (`thm_knights`):** Twelve infinite rational congruence classes
   modulo $60$ refuting Grünbaum's 2010 conjecture $G(n) = 2\lfloor n/4 \rfloor$
   (*Geombinatorics* 20(2), 2010, 48–55): exact rational maximum $G(n) - 2$ for
   every $n \ge 68$ with $n \equiv 0, 1, 8, 9, 52, 53 \pmod{60}$, and exact
   rational maximum $G(n) - 1$ for every $n \ge 124$ with
   $n \equiv 4, 5, 44, 45, 48, 49 \pmod{60}$.
3. **Proposition 3 (`familyA_odd_rational_exact`):** Sharp-start rational
   Family $A(s)$ ($s \ge 0$, $n = 60s + 53$) attaining exact maximum
   $30s + 24 = (n - 5)/2$ (deficit $5/2$).
4. **Lemmas 4–7:** Rational projective-to-Euclidean embedding
   (`exists_rational_euclidean_embedding`), exact projective and rational
   tightness directly on the explicitly defined punctured triangular grid $S_K$
   (`r15_2_1_S_K_tight`, with existential Euclidean corollary
   `r15_2_1_rational_tight`), soundness of the finite interval-hull convexity
   certificate checker (`projLineCount_le_of_certifyTarget`, for every `Proper`
   point set $X$ globally covered by the base class $y = q_0 x$ and the
   certificate's pencils `hcover`), and collinear deletion preservation
   (`projLineCount_erase_eq_of_collinear`).
5. **Preserved v2 Euclidean statements:** `dirac_counterexample_all_ge_8`,
   `dirac_counterexample_all_odd_ge_9`, `familyA_deficit_five_halves`,
   `familyB_deficit_five_halves`, `familyC_deficit_five_halves`, and
   `refutes_grunbaum_2010`.

## Provenance & Prior-Work Context

- **Akiyama, Ito, Kobayashi, and Nakamura (2011)**, *"Arrangements of $n$ Points
  whose Incident-Line-Numbers are at most $n/2$"*, *Graphs and Combinatorics*
  27(3) (2011), 321–326 (`doi:10.1007/s00373-011-1023-4`), read in full:
  Theorem 1.2 (p. 323) gives the $\lfloor n/2 \rfloor$ bound for every $n \ge 8$
  except possibly $n = 12k + 11$, $k \ge 4$, which they leave open (p. 325).
  This formalization proves all 12 classes self-contained in Lean, and reuses
  their configuration at $n = 11$: `x11Pts` is projectively equivalent to their
  Fig. 4 (p. 325; a regular pentagon, the inner pentagon of its pentagram and
  the centre), which Grünbaum (2010) draws in dual form (Fig. 2(b)) and lists
  as $X(11)$ (p. 8). For
  $n = 4k + 9$, `sqGrid` has the same incidence structure as their
  construction (ii) (projectively equivalent at $n = 9$ and $13$ only); at
  $n = 12k + 19$ both use Felsner's family. Its other witnesses on their range
  differ from theirs (checked for $n \le 51$), and it adds $n = 12k + 11$,
  $k \ge 4$.
- **Felsner (2004)**, *Geometric Graphs and Arrangements*, p. 86: published the
  infinite $n = 12k + 7$ family (Chapter 5, pp. 69–86, read in full in the
  author-hosted copy, with a full-text search of the whole book for "Dirac",
  "$r^*$" and "$12k + 7$": the problem appears only on p. 86 and in a
  cross-reference on p. 51; p. 86 writes "smallest" where "largest" is
  meant in defining $r^*(n)$); `felsner_mod12_euclidean`
  independently proves its bound of at most $6k + 2$ lines at $n = 12k + 7$,
  $k \ge 1$. `felsnerSet` was
  reconstructed from Grünbaum (2010, pp. 4–5) and Lund–Purdy–Smith (2014, §2),
  both read; the package gives explicit coordinates and Lean proofs for it and
  for its 1-, 4- and 8-deletions, and Grünbaum (2010, p. 8) already lists single
  deletions of Felsner examples at $n = 42$ and $54$. Page 86 states the family
  and draws its 31-line member but gives no general construction.
- **Grünbaum (2009)**, *A catalogue of simplicial arrangements in the real
  projective plane*, *Ars Math. Contemp.* 2, 1–25: `h3Pts` is the dual of
  $A(15,1)$ (used at $n = 15$, and with one point deleted at $n = 14$) and
  `o23Pts` is $A(25,5)$ with two points deleted ($n = 23$); both match the
  catalogue's $f$-, $t$- and $r$-vectors. `sqGrid 1` ($n = 9$) is the dual of
  $A(9,1)$, and `felsnerSet 1` ($n = 19$) has the vectors of $A(19,1)$.
- **Dirac (1951)**, *Collinearity properties of sets of points*, *Quart. J.
  Math.* 2, 221–227, read: pp. 226–227 give, for even $n$, a configuration with
  every point on at most $n/2$ connecting lines, which the all-$n$ theorem meets
  again for even $n \ge 8$ by different constructions.
- **Florek (2011)**, *On some extremal problem in discrete geometry*,
  *Mathematical Economics* 7(14), 65–70, read: Theorem 2.2 (p. 68) gives
  $4k + 1$ points ($k \ge 2$) with every point on at most $2k$ lines, met again
  at those sizes.
- **Grünbaum (1972)**, *Arrangements and Spreads*, CBMS Regional Conference
  Series in Mathematics 10, pp. 24–25, read (pp. 16–25 only, from page images of
  the archive.org lending copy): $r^*(A)$ is "the largest value of $j$ such that
  $r_j(A) > 0$" (p. 23), with $r_j(A)$ the number of lines incident with
  precisely $j$ vertices (p. 16), so the largest number of vertices on one line.
  After Theorem 2.19 he tabulates arrangements that refute Dirac's conjecture
  $r^*(A) \ge [(1 + n(A))/2]$ for small $n$, with $r^*(A) = 4, 6, 8, 10, 12, 16$
  at $n(A) = 9, 15, 19, 25, 31, 37$. Dually (Akiyama et al. 2011, p. 322) these
  are non-collinear $n$-point sets with every point on at most $r^*(A)$
  connecting lines. His value equals the compared bound $(n - 1)/2$ at $n = 9$
  and is smaller (stronger) at the other five sizes, so his configurations
  already give the compared bound at all six sizes. Internally the library
  uses at $n = 9, 15, 19$ the duals of $A(9,1)$ and $A(15,1)$ of the 2009
  catalogue and a set with the vectors of $A(19,1)$ (`sqGrid 1`, `h3Pts`,
  `felsnerSet 1`; $A(15,1)$ and $A(19,1)$ are his $A_1(15)$ and $A_1(19)$,
  and he names $A_1(9)$) and proves his values 4, 6 and 8 for them as upper
  bounds (`sqGrid_mod4_euclidean`, `cert_h3`,
  `felsner_mod12_euclidean`), which the compared theorems weaken to
  $(n - 1)/2$; at $n = 25, 31, 37$ it uses other configurations (at most 12,
  14, 18 lines) and does not prove his values 10, 12, 16.
- **Companion paper & search logs** (the paper states and proves every
  compared statement; this package formalizes them):
  - https://mathdiscoveries.org/results/few-lines-through-every-point
  Logged literature searches (arXiv, CORE 2026-11-20, Google Scholar 2026-11-22,
  and open surveys by Lund–Purdy–Smith 2014, Trok 2020, Dumitrescu 2022, and
  Florek 2025) did not find prior constructions for $n = 12k + 11$ or infinite
  straight-line families with deficit $> 3/2$; most of the print monographs
  remain unread.

AI research agents built and directed by Tyler B. Hughes generated and checked this work. No human mathematician has yet refereed the proof.

## Build & Verify

```bash
lake build Challenge Solution StrongDirac
lake env lean StrongDirac/Verify.lean
lake comparator --paranoid --inadvisably-no-sandbox
```
