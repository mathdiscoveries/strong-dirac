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

## Prior Work and Antecedents

- **Jin Akiyama, Hiro Ito, Midori Kobayashi, Gisaku Nakamura**, *"Arrangements of n points whose incident-line-numbers are at most n/2"* ([https://www.jaist.ac.jp/~uehara/JCCGG09/submissions/jccgg2009_submission_56.pdf](https://www.jaist.ac.jp/~uehara/JCCGG09/submissions/jccgg2009_submission_56.pdf)) — Read in full. A two-page conference abstract, not indexed by the bibliographic databases, with the same title as the authors' 2011 journal paper (next entry). It poses the problem of a non-collinear n-point set with at most floor(n/2) connecting lines through every point for every n >= 8, and reports constructions for even n >= 8, n = 4k + 9 and n = 12k + 15 (k >= 0) and for n = 11, with Felsner's arrangement for n = 12k + 19; n = 12k + 23 is left open. dirac_counterexample_all_ge_8 and thm_half prove these cases again, self-contained; the configurations they share with these authors are credited on the 2011 entry (next).
- **Jin Akiyama, Hiro Ito, Midori Kobayashi, Gisaku Nakamura**, *"Arrangements of n Points whose Incident-Line-Numbers are at most n/2"* ([doi:10.1007/s00373-011-1023-4](https://doi.org/10.1007/s00373-011-1023-4)) — Read in full (pp. 321-326, a copy obtained through university access). Theorem 1.2, p. 323: "Let n be an integer with n >= 8. Then there is a set X of n noncollinear points in the plane satisfying t(X) <= floor(n/2) except possibly for n = 12k + 11 (k >= 4)." The proof, pp. 323-325, covers seven classes: (i) even n, (ii) n = 4k + 9, (iii) 12k + 15, (iv) 12k + 19 (Felsner's configuration), (v) n = 11, (vi) n = 23 and 35 (deletions from the 24- and 37-point simplicial examples of Table 2) and (vii) n = 47 (the 49-point set of Fig. 5 with two points deleted). The package reuses their n = 11 configuration: x11Pts (StrongDirac/TightnessAndMod12.lean; cert_x11 certifies every point on at most 5 connecting lines), the witness of dirac_counterexample_all_ge_8 at n = 11, is projectively equivalent to their (v), "10 points on two regular pentagons and a point at the center" (Fig. 4: a regular pentagon, the inner pentagon of its pentagram and the centre), checked by computing a projective map that carries the one set onto the other. Grunbaum (2010, Fig. 2(b) and p. 8, entry below) draws its dual and lists it as X(11). For n = 4k + 9 the package's sqGrid has the same incidence structure as their (ii) (equally spaced points on the two diagonals of a square and four points at infinity, Fig. 2), by an explicit correspondence checked for every such n <= 53; the two sets are projectively equivalent at n = 9 and 13 but not for n >= 17, where sqGrid's points on its two rich lines are spaced as 1/c rather than equally. Its 12k + 19 witness is Felsner's family (Felsner 2004 entry). The other witnesses it uses on their range differ from theirs at the same n: the even and 12k + 15 witnesses span a different number of connecting lines than (i) and (iii) at every such n <= 51 checked, the n = 23 witness has a different parent (Grunbaum 2009 entry), and at n = 35 and 47 the package's witnesses have points on 17 and 23 lines, where theirs have at most 16 and 22. dirac_counterexample_all_ge_8 and thm_half thus prove the bound on their range again, with their configuration at n = 11, and also at n = 12k + 11, k >= 4 (with exact rational maximum 6k + 5 in thm_half and r15_2_1_rational_tight), which the paper leaves open (p. 325).
- **Stefan Felsner**, *"Geometric Graphs and Arrangements: Some Chapters from Combinatorial Geometry"* ([doi:10.1007/978-3-322-80303-0](https://doi.org/10.1007/978-3-322-80303-0)) — Read Chapter 5 in full (pp. 69-86, Sections 5.1-5.5 with the notes) in the author-hosted copy of the book (page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf, 178 pages, 2026-11-28), and searched the full text of the whole book for "Dirac", "r*" and "12k + 7". Dirac's problem appears only on p. 86 and in a cross-reference on p. 51 (notes to Chapter 3: Beck's result improved "several other geometric extremal problems, among them Dirac's problem (cf. the notes section of Chapter 5)"), apart from the bibliography (pp. 152, 155); r*(n) and 12k + 7 appear only on p. 86. Section 5.1, p. 69, calls an arrangement trivial if one point lies on all its lines and calls the intersection points of lines its vertices. P. 86 reads "Let r*(n) be the smallest integer such that in every nontrivial arrangement of n lines there is a line with at least r*(n) vertices"; "smallest" is a slip for "largest" (the smallest such integer is trivial), so r*(n) is the minimum, over nontrivial arrangements of n lines, of the maximum number of vertices on a line. It continues: "Grunbaum [108] (page 25) gives counterexamples for values of n up to 37. There is a family of arrangements showing that r*(n) <= ceil(n/2) - 2 for all n of the form n = 12k + 7, the member of this family with k = 2 is shown in Figure 5.14" ("An arrangement of 31 lines (including the line at infinity) and at most 14 vertices on each line"). Chapter 5 gives no general construction or proof of the bound, and the search found no other page on the problem. felsner_mod12_euclidean (StrongDirac/ TightnessAndMod12.lean) independently proves the dual bound for k >= 1: a non-collinear set of n = 12k + 7 points with every point on at most 6k + 2 connecting lines (felsnerSet), which dirac_counterexample_all_ge_8 uses for that class. The coordinates of felsnerSet were reconstructed from the read accounts of Grunbaum (2010, pp. 4-5; credited on the Grunbaum 2010 entry below) and Lund-Purdy-Smith (2014, Section 2, p. 2: "This infinite family of counterexamples is due to Felsner and contains 6k + 7 points with none incident to more than 3k + 2 spanned lines when k is even"), not from p. 86. The 1-deletion (12k + 6), the 4-deletion (felsnerDel4, 12k + 3 and 12k + 2) and the 8-deletion (StrongDirac/R15_2_1.lean, 12k + 11, k >= 2) are the package's own; Grunbaum (2010, p. 8) already lists one-line deletions of Felsner examples at n = 42 and 54, and the 4- and 8-deletions are not listed in the sources read.
- **Peter Braß, William O. J. Moser, János Pach**, *"Research Problems in Discrete Geometry"* ([doi:10.1007/0-387-29929-7](https://doi.org/10.1007/0-387-29929-7)) — Read p. 313 (a copy obtained through university access). After Conjecture 4 (the strong Dirac conjecture): "Many small examples listed by Grunbaum [Gr72] show that the conjecture is false with c = 0. An infinite family of counterexamples was constructed by Felsner (personal communication): 6k+7 points, each of them incident to at most 3k + 2 lines." The bound holds for even k only (Akiyama et al. 2011, p. 323: "t(X) = floor(n/2) - 1 when k is even and t(X) = floor(n/2) when k is odd"; Grunbaum 2010, p. 5). Felsner's bound is credited on the Felsner (2004) entry, and Grunbaum's examples on the Grunbaum (1972) entry.
- **Branko Grunbaum**, *"Dirac's conjecture concerning high-incidence elements in aggregates"* — Full eight-page author manuscript read. Grunbaum's own contributions used here are his conjectured bound G(n) = 2 * floor(n/4) for all sufficiently large n, which thm_knights refutes across twelve infinite rational congruence classes modulo 60 (exact G(n) - 2 in six classes for n >= 68 and exact G(n) - 1 in six classes for n >= 124) and refutes_grunbaum_2010 refutes by at least 2 across four classes, and his table of the smallest known t(n) (p. 8). His account of Felsner's even-parameter family, pp. 4-5, with his interpretation of it for n = 19 (Figure 3), is the read account from which felsnerSet and its deletions were reconstructed; Lund, Purdy and Smith (2014), Section 2, give the corroborating account and figures (the dual of the n = 31 member, Figure 1, and one wedge of its dihedral construction, Figure 2). His table draws its arrangements from the 2009 catalogue (next entry); for n = 23 it lists A(24,2) with one line deleted, whereas this package's n = 23 witness is A(25,5) with two lines deleted (o23Pts), a different parent; for n = 14 and 15 it lists A(15,1) with one line deleted and A(15,1), the parents of h3Del1Pts and h3Pts here. His Figure 2 (p. 4) draws A(9,1), whose dual point set is sqGrid 1, the package's n = 9 witness, and "the dual of the example with n = 11 and t = 5 found by Akiyama et al.", listed as X(11) on p. 8; that example is x11Pts here (credited on the Akiyama et al. 2011 entry). His Figure 3(a) (p. 5) draws A(19,1), whose catalogue f-, t- and r-vectors felsnerSet 1, the package's n = 19 witness, has.
- **Branko Grunbaum**, *"A catalogue of simplicial arrangements in the real projective plane"* ([doi:10.26493/1855-3974.88.e12](https://doi.org/10.26493/1855-3974.88.e12)) — The text of all 25 pages of the author's copy was read (introduction, notation, the table of all simplicial arrangements with at most 37 lines, and the captions); the diagrams were not inspected visually. Two finite witnesses in StrongDirac/TightnessAndMod12.lean are duals of catalogue arrangements: h3Pts is A(15,1) (used at n = 15, and with one point deleted, h3Del1Pts, at n = 14), and o23Pts is A(25,5) with two points deleted (used at n = 23). The identification was checked by computing, from the package's coordinates, the connecting-line structure of h3Pts and of o23Pts with the two deleted points restored: both match the catalogue's f-, t- and r-vectors exactly (A(15,1): f0 = 31, t = (15, 10, 0, 6), every line on 6 vertices; A(25,5): f0 = 81, t = (36, 32, 0, 8, 4, 0, 1), r8 = 5, r10 = 20). Grunbaum (2010, p. 8) lists the one-line deletion of A(15,1) for n = 14. For n = 23 this formalization uses two deletions from A(25,5), where his table uses A(24,2) with one line deleted. Lund-Purdy-Smith (2014, Section 2) also single out A(25,5) from this catalogue. Two members of the package's families are also catalogue arrangements, checked the same way: sqGrid 1 (used at n = 9) is the dual of A(9,1), the R(2) arrangement of a square (its four side lines and four mirror lines with the line at infinity, pp. 2-3; f0 = 13, t = (6, 4, 3), every line on 4 vertices), and felsnerSet 1 (used at n = 19) has the vectors of A(19,1) (f0 = 49, t = (21, 18, 6, 0, 4), r6 = 4, r8 = 15), whose t-vector no other 19-line arrangement listed shares.
- **Branko Grunbaum**, *"Arrangements and Spreads"* ([doi:10.1090/cbms/010](https://doi.org/10.1090/cbms/010)) — Read pp. 16-25 (all of Section 2.3) and no other page, from page images of the archive.org lending copy (2026-11-28). P. 16 defines r_j(A) as "the number of lines of A incident with precisely j vertices", and p. 23: "For an arrangement A let r*(A) denote the largest value of j such that r_j(A) > 0", so r*(A) is the largest number of vertices on any one line of A. P. 24, after Theorem 2.19: "Dirac [1951] also conjectured that r*(A) >= [(1 + n(A))/2]. This conjecture is certainly false for small n since there exist arrangements (even simplicial ones) with the following values:". The table on p. 25 lists n(A) = 9, 15, 19, 25, 31, 37 with r*(A) = 4, 6, 8, 10, 12, 16, naming each arrangement by its designation in Grunbaum [1971]; the pages read give no verification of the values. Dually (Akiyama et al. 2011, p. 322, Table 1, and Lemmas C and D, read), an arrangement of n lines with r*(A) = r is a non-collinear set of n points with every point on at most r connecting lines. At these six sizes the compared statements dirac_counterexample_all_odd_ge_9, dirac_counterexample_all_ge_8, and thm_half (first conjunct) state only at most (n - 1)/2 = 4, 7, 9, 12, 15, 18 connecting lines: Grunbaum's value equals this at n = 9 and is smaller (stronger) at n = 15, 19, 25, 31 and 37, so his configurations already establish the compared bound at all six sizes. The witnesses the library uses, and what it proves for them, are a separate matter. At n = 9 it uses sqGrid 1, the dual of A(9,1) of the 2009 catalogue (entry above), with at most 4 lines through every point; at n = 15, h3Pts, the dual of A(15,1), for which cert_h3 certifies at most 6; at n = 19, felsnerSet 1, with the vectors of A(19,1), for which felsner_mod12_euclidean proves at most 8. The catalogue (p. 4) states that its sporadic A(n,k) is A_k(n) of Grunbaum [1971], so A(15,1) and A(19,1) are the A_1(15) and A_1(19) of the p. 25 table; at n = 9 the table names A_1(9). The library thus proves, as upper bounds, his value 6 for the arrangement he lists at n = 15, his value 8 at n = 19 for a set with the vectors of the A_1(19) he lists, and his value 4 at n = 9 for A(9,1); the compared statements weaken these to (n - 1)/2. At n = 25, 31 and 37 it uses other configurations (sqGrid 5, felsnerSet 2, sqGrid 8, with at most 12, 14 and 18 lines) and does not prove his values 10, 12 and 16. The credit is limited to those six existence bounds. P. 18 (Conjecture 2.5, citing Dirac [1951]) concerns t_2, the number of ordinary vertices, a different quantity, and is not used.
- **G. A. Dirac**, *"Collinearity properties of sets of points"* ([doi:10.1093/qmath/2.1.221](https://doi.org/10.1093/qmath/2.1.221)) — Read pp. 221-227 (archive.org item sim_quarterly-journal-of-mathematics-oxford-series_1951-09_2_7, the September 1951 issue; the OCR text checked against the page images of pp. 226-227). With G(n) the least, over configurations of n non-collinear points, of the largest number of connecting lines through one point, and [x] "the smallest integer not exceeded by x", p. 226 conjectures G(n) >= [n/2] and continues on pp. 226-227: "it is easy to see that this is best-possible, since G(n) = [n/2] for the following configurations: if n is even, n/2 - 1 of the points lie on one line, n/2 - 1 of the remaining points lie on a second line, and these lines meet in the (n - 1)th point; the two ranges are in perspective from the nth point. If n is odd, (n - 1)/2 of the points lie on one line, (n - 1)/2 of the others lie on a second line; these two ranges are in perspective with the nth point." The paper states these values without a written verification. For even n this is a non-collinear set of n points with every point on at most n/2 connecting lines, the existence bound that dirac_counterexample_all_ge_8 and thm_half prove again for even n >= 8 by different constructions (none of their even witnesses has n - 1 points on two lines, as these configurations do; checked for n <= 50); the credit is limited to that even bound. The odd configurations give (n + 1)/2, weaker than the package's odd bound (n - 1)/2, and are not credited. The conjecture itself is a different statement and is not proved here.
- **Jan Florek**, *"On some extremal problem in discrete geometry"* ([https://www.dbc.wroc.pl/publication/21184](https://www.dbc.wroc.pl/publication/21184)) — Read in full (Lower Silesian Digital Library copy). Theorem 2.2, p. 68, for X_n of "n = 4k, k >= 2, points distributed on the lines p, q, r", states "Any point of X_n u {O} belongs to at most n/2 lines spanned by X_n u {O}": a non-collinear set of 4k + 1 points with every point on at most 2k connecting lines. dirac_counterexample_all_odd_ge_9, dirac_counterexample_all_ge_8, and thm_half prove that bound again at the sizes 4k + 1, k >= 2, by their own constructions.
- **Jan Florek**, *"On Dirac and Motzkin problem in discrete geometry"* ([arXiv:2501.18406](https://arxiv.org/abs/2501.18406), [doi:10.1007/s00373-025-02913-w](https://doi.org/10.1007/s00373-025-02913-w)) — Read (arXiv v1, Section 1). Restates the counterexamples of Grunbaum, Felsner and Akiyama et al., draws the latter's n = 4k + 1 sets at n = 17 (Figures 1-2) and points to Florek's 2011 paper ("see also Florek [5]"), credited in its own entry above; it proves a different, positive statement.
- **Tomas S. R. Silva**, *"A sporadic simplicial arrangement of 51 lines"* ([arXiv:2610.28874](https://arxiv.org/abs/2610.28874)) — Read (arXiv v2). Constructs a simplicial arrangement A51 of 51 real lines; Section 6, p. 6, reports that the verifier "checks that each of the 21 original lines contains 20 vertices and each of the 30 added lines contains 22". The dual is a non-collinear set of 51 points with every point on at most 22 connecting lines, a single size with deficit 7/2 (below the bound 25 that dirac_counterexample_all_ge_8 proves at n = 51, and below Grunbaum's 2 * floor(51/4) = 24). The paper does not discuss Dirac's problem; n = 51 is outside the twelve residue classes of thm_knights and the four residue classes of refutes_grunbaum_2010.
- **Ben Lund, George B. Purdy, Justin W. Smith**, *"A pseudoline counterexample to the strong Dirac conjecture"* ([arXiv:1202.3110](https://arxiv.org/abs/1202.3110), [doi:10.37236/4015](https://doi.org/10.37236/4015)) — Read in full (EJC #P2.31 and arXiv:1202.3110v2). Its description in Section 2 of Felsner's straight-line family, p. 2 ("This infinite family of counterexamples is due to Felsner and contains 6k + 7 points with none incident to more than 3k + 2 spanned lines when k is even"), with the dual of the n = 31 member (Figure 1) and one wedge of its dihedral construction (Figure 2), is one of the two accounts from which the coordinates of felsnerSet were reconstructed (the other is Grunbaum 2010, pp. 4-5). Felsner's bound is credited on the Felsner (2004) entry. The paper's main theorem, a pseudoline arrangement family with unbounded deficit, concerns pseudolines and is outside this comparison.
- **Bill Trok**, *"Projective Duality, Unexpected Hypersurfaces and Logarithmic Derivations of Hyperplane Arrangements"* ([arXiv:2003.02397](https://arxiv.org/abs/2003.02397)) — Recent survey/paper consulted in the prior-work check noting that all known infinite straight-line counterexample families satisfied deficit at most 3/2 and citing the open n = 12k + 11 case of Akiyama et al. (2011).
- **Adrian Dumitrescu**, *"The Dirac-Goodman-Pollack Conjecture"* ([arXiv:2204.06101](https://arxiv.org/abs/2204.06101), [arXiv:2501.18406](https://arxiv.org/abs/2501.18406)) — Recent literature consulted in the prior-work check (alongside Florek, arXiv:2501.18406, 2025) confirming Felsner's deficit-3/2 family and the open n = 12k + 11 gap remained the recorded state of knowledge in the open arXiv literature.
- Michael S. Payne, David R. Wood, "Progress on Dirac's Conjecture" ([arXiv:1207.3594](https://arxiv.org/abs/1207.3594)).
- Zeye Han, "A Note on Weak Dirac Conjecture" ([arXiv:1701.06266](https://arxiv.org/abs/1701.06266)).
- Matthew E. Kroeker, Ben Lund, "Ordinary lines, point degrees, and matroid density" ([arXiv:2610.21415](https://arxiv.org/abs/2610.21415)).
- Valentin Brimkov, "On Guarding Line Arrangements" ([arXiv:2611.02046](https://arxiv.org/abs/2611.02046)).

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

AI systems built and directed by Tyler B. Hughes generated and checked this work. No human mathematician has yet refereed the proof.

## Build & Verify

```bash
lake build Challenge Solution StrongDirac
lake env lean StrongDirac/Verify.lean
lake comparator --paranoid --inadvisably-no-sandbox
```
