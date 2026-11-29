/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
import StrongDirac

/-!
# Palomar Solution: All `n ≥ 8` Half-Line Bound, Twelve Modulo-60 Rational Families, and Interval-Hull Soundness
-/

@[expose] public section

namespace StrongDiracChallenge

/-! ### Euclidean Plane `ℝ²` Definitions -/

/-- Three points in `ℝ²` are collinear when their signed triangle area vanishes. -/
def CollinearR2 (a b c : ℝ × ℝ) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) = 0

/-- A finite point set in `ℝ²` is not all contained in a single line. -/
def NonCollinearR2 (P : Finset (ℝ × ℝ)) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ¬ CollinearR2 a b c

/-- The Euclidean line through `a` and `b` in `ℝ²`. -/
def lineR2 (a b : ℝ × ℝ) : Set (ℝ × ℝ) := {r : ℝ × ℝ | CollinearR2 a b r}

open Classical in
/-- The finite set of distinct connecting lines through `a` spanned by `P`. -/
noncomputable def spannedLinesR2 (P : Finset (ℝ × ℝ)) (a : ℝ × ℝ) : Finset (Set (ℝ × ℝ)) :=
  (P.erase a).image (lineR2 a)

/-- The exact number of connecting lines through `a` spanned by `P`. -/
noncomputable def lineCountR2 (P : Finset (ℝ × ℝ)) (a : ℝ × ℝ) : ℕ :=
  (spannedLinesR2 P a).card

/-- Grünbaum's 2010 conjectured lower bound `G(n) = 2 * ⌊n / 4⌋`. -/
def grunbaumVal (n : ℕ) : ℕ := 2 * (n / 4)

/-- A point in `ℝ²` with rational coordinates. -/
def IsRationalPt (a : ℝ × ℝ) : Prop :=
  ∃ q : ℚ × ℚ, a = ((q.1 : ℝ), (q.2 : ℝ))

/-- A finite point set in `ℝ²` all of whose points have rational coordinates (`P ⊆ ℚ²`). -/
def IsRationalSet (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ P, IsRationalPt a

/-! ### Projective Plane `ℝP²` Definitions -/

/-- Integer homogeneous coordinates `(x, y, z)` representing a point in `ℝP²`. -/
abbrev Pt : Type := ℤ × ℤ × ℤ

/-- A homogeneous triple represents a projective point when it is nonzero. -/
def Nonzero (p : Pt) : Prop := p ≠ (0, 0, 0)

/-- `3 × 3` determinant `det [p, q, r]` in `ℤ`. -/
def det (p q r : Pt) : ℤ :=
  p.1 * (q.2.1 * r.2.2 - q.2.2 * r.2.1) -
  p.2.1 * (q.1 * r.2.2 - q.2.2 * r.1) +
  p.2.2 * (q.1 * r.2.1 - q.2.1 * r.1)

/-- Two homogeneous triples represent the same projective point in `ℝP²`. -/
def SamePt (p q : Pt) : Prop :=
  ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧
    a * p.1 = b * q.1 ∧ a * p.2.1 = b * q.2.1 ∧ a * p.2.2 = b * q.2.2

/-- A finite set of homogeneous triples represents `X.card` distinct points of `ℝP²`. -/
def Proper (X : Finset Pt) : Prop :=
  (∀ p ∈ X, Nonzero p) ∧ (∀ p ∈ X, ∀ q ∈ X, SamePt p q → p = q)

/-- Three points of `X` are not collinear in `ℝP²`. -/
def NonCollinear (X : Finset Pt) : Prop :=
  ∃ p ∈ X, ∃ q ∈ X, ∃ r ∈ X, det p q r ≠ 0

/-- The projective line spanned by `p` and `q`, as a set of homogeneous triples. -/
def projLine (p q : Pt) : Set Pt := {r : Pt | det p q r = 0}

open Classical in
/-- The finite set of distinct projective lines through `p` spanned by `X`. -/
noncomputable def spannedProjLines (X : Finset Pt) (p : Pt) : Finset (Set Pt) :=
  (X.erase p).image (projLine p)

/-- The exact number of distinct projective lines through `p` spanned by `X`. -/
noncomputable def projLineCount (X : Finset Pt) (p : Pt) : ℕ :=
  (spannedProjLines X p).card

/-! ### Interval-Hull Convexity Certificate Checker Definitions -/

/-- A linear pencil class of projective points `(p, q, d)` with `|d| ≤ B1 * t + B0`
and `d ≡ rho (mod 2)`. -/
structure Pencil where
  p : ℤ
  q : ℤ
  rho : ℤ
  B1 : ℕ
  B0 : ℕ

/-- Membership of a point `x : Pt` in a pencil `P` at parameter `t : ℕ`. -/
def Pencil.Mem (P : Pencil) (t : ℕ) (x : Pt) : Prop :=
  x.1 = P.p ∧ x.2.1 = P.q ∧
  -((P.B1 * t + P.B0 : ℕ) : ℤ) ≤ x.2.2 ∧
  x.2.2 ≤ ((P.B1 * t + P.B0 : ℕ) : ℤ) ∧
  x.2.2 % 2 = P.rho % 2

/-- Derived affine-interval parameters of a non-parallel pencil `P` relative to
base direction `(1, q0)` and scale `Lam`. -/
structure AffPencil where
  mu : ℕ
  lc : ℤ
  ht : ℤ
  h0 : ℤ
  zc : ℤ
  z0 : ℤ

/-- Compute the derived affine-interval parameters of `P` relative to `(1, q0)` and `Lam`. -/
def Pencil.toAff (q0 : ℤ) (Lam : ℕ) (P : Pencil) : AffPencil :=
  let D : ℤ := P.q - q0 * P.p
  let f : ℕ := Lam / D.natAbs
  let sg : ℤ := if 0 < D then 1 else -1
  let lc : ℤ := -sg * (f : ℤ) * P.p
  { mu := 2 * f
    lc := lc
    ht := (f : ℤ) * (P.B1 : ℤ)
    h0 := (f : ℤ) * (P.B0 : ℤ)
    zc := lc
    z0 := sg * (f : ℤ) * P.rho }

/-- Whether `ap` can produce a coordinate `z ≡ σ (mod mu)` at offset `c`. -/
def AffPencil.isActive (ap : AffPencil) (c : ℤ) (σ : ℕ) : Bool :=
  ((σ : ℤ) - (ap.zc * c + ap.z0)) % (ap.mu : ℤ) == 0

/-- Maximum of `f` over a nonempty list (returns `0` on `[]`). -/
def listMax {α : Type*} (f : α → ℤ) : List α → ℤ
  | [] => 0
  | [a] => f a
  | a :: b :: rest => max (f a) (listMax f (b :: rest))

/-- Candidate residues `σ < M` hit by at least one pencil in `aps` at offset `c`. -/
def candSigmas (M : ℕ) (aps : List AffPencil) (c : ℤ) : List ℕ :=
  (aps.flatMap fun ap =>
    if ap.mu = 0 then []
    else
      let z : ℕ := ((ap.zc * c + ap.z0) % (ap.mu : ℤ)).toNat
      (List.range (M / ap.mu)).map fun k => z + k * ap.mu).eraseDups

/-- List of `(σ, activePencils)` for all `σ < M` where at least one pencil is active at `c`. -/
def activeList (M : ℕ) (aps : List AffPencil) (c : ℤ) : List (ℕ × List AffPencil) :=
  (candSigmas M aps c).filterMap fun σ =>
    let act := aps.filter (fun ap => ap.isActive c σ)
    if act.isEmpty then none else some (σ, act)

/-- Upper hull term `((lc * c + ht * t + h0) - σ) / M`. -/
def hiTerm (M : ℕ) (σ : ℕ) (c t : ℤ) (ap : AffPencil) : ℤ :=
  (ap.lc * c + ap.ht * t + ap.h0 - (σ : ℤ)) / (M : ℤ)

/-- Lower hull term `(σ - (lc * c - ht * t - h0)) / M`. -/
def loTerm (M : ℕ) (σ : ℕ) (c t : ℤ) (ap : AffPencil) : ℤ :=
  ((σ : ℤ) - (ap.lc * c - ap.ht * t - ap.h0)) / (M : ℤ)

/-- Hull upper bound summed over all active `(σ, act)` entries. -/
def hullSum (M : ℕ) (act : List (ℕ × List AffPencil)) (c t : ℤ) : ℤ :=
  act.foldl (fun acc entry =>
    let σ := entry.1
    let ps := entry.2
    acc + (listMax (hiTerm M σ c t) ps + listMax (loTerm M σ c t) ps + 1)) 0

/-- Ray slope sum over all active `(σ, act)` entries for step `(Δc, Δt)`. -/
def slopeSum (M : ℕ) (act : List (ℕ × List AffPencil)) (Δc Δt : ℤ) : ℤ :=
  act.foldl (fun acc entry =>
    let ps := entry.2
    acc + (listMax (fun ap => (ap.lc * Δc + ap.ht * Δt) / (M : ℤ)) ps +
           listMax (fun ap => (ap.ht * Δt - ap.lc * Δc) / (M : ℤ)) ps)) 0

/-- First step `tp : ℕ` where `A1 * tp + k0 ≥ 0` (for `A1 > 0`). -/
def firstStep (A1 : ℕ) (k0 : ℤ) : ℕ :=
  if 0 ≤ k0 then 0 else ((-k0).toNat + A1 - 1) / A1

/-- Check one `c0` residue across all `t0 ∈ [0, Qt)`. -/
def checkC0 (M : ℕ) (aps : List AffPencil) (TB1 TB0 Qc Qt N1 N0 A1 : ℕ) (c0 : ℤ) : Bool :=
  let act := activeList M aps c0
  let sl0 := slopeSum M act 0 (Qt : ℤ)
  let sl1 := slopeSum M act ((TB1 * Qt : ℕ) : ℤ) (Qt : ℤ)
  let needSlope : ℤ := ((N1 * Qt : ℕ) : ℤ)
  (sl0 ≤ needSlope) && (sl1 ≤ needSlope) &&
  ((List.range Qt).all fun t0 =>
    let k0 : ℤ := (((TB1 * t0 + TB0 : ℕ) : ℤ) - c0) / (Qc : ℤ)
    let tp : ℕ := firstStep A1 k0
    let tStart : ℤ := ((t0 + Qt * tp : ℕ) : ℤ)
    let cTop : ℤ := c0 + (Qc : ℤ) * ((A1 : ℤ) * (tp : ℤ) + k0)
    let needStart : ℤ := (N1 : ℤ) * tStart + (N0 : ℤ)
    (hullSum M act c0 tStart ≤ needStart) && (hullSum M act cTop tStart ≤ needStart))

/-- Header precondition checks of `certifyTarget` (excluding the `c0` loop). -/
def certifyHeader (q0 : ℤ) (Lam : ℕ) (pencils : List Pencil)
    (rho0 TB1 _TB0 Qc Qt : ℕ) : Bool :=
  let M := 2 * Lam
  let A1 := (TB1 * Qt) / Qc
  (0 < Lam) && (0 < Qc) && (0 < Qt) && (0 < A1) &&
  (Qc % 2 == 0) && ((TB1 * Qt) % Qc == 0) && (rho0 < 2) &&
  (pencils.all fun P =>
    let D := P.q - q0 * P.p
    let ap := P.toAff q0 Lam
    (D != 0) && ((Lam : ℤ) % D == 0) &&
    ((ap.lc * (Qc : ℤ)) % (M : ℤ) == 0) &&
    ((ap.ht * (Qt : ℤ)) % (M : ℤ) == 0))

/-- Top-level executable certificate verifying the hull upper bound for a target class
across all `t : ℕ` and all valid offsets `c ≥ 0`. -/
def certifyTarget (q0 : ℤ) (Lam : ℕ) (pencils : List Pencil)
    (rho0 TB1 TB0 Qc Qt N1 N0 : ℕ) : Bool :=
  let M := 2 * Lam
  let A1 := (TB1 * Qt) / Qc
  let aps := pencils.map (Pencil.toAff q0 Lam)
  certifyHeader q0 Lam pencils rho0 TB1 TB0 Qc Qt &&
  ((List.range (Qc / 2)).all fun j =>
    checkC0 M aps TB1 TB0 Qc Qt N1 N0 A1 ((2 * j + rho0 : ℕ) : ℤ))

/-! ### Private Bridge to `StrongDirac.HullCert` -/

private def Pencil.toLib (P : Pencil) : StrongDirac.HullCert.Pencil :=
  { p := P.p, q := P.q, rho := P.rho, B1 := P.B1, B0 := P.B0 }

private def AffPencil.toLib (ap : AffPencil) : StrongDirac.HullCert.AffPencil :=
  { mu := ap.mu, lc := ap.lc, ht := ap.ht, h0 := ap.h0, zc := ap.zc, z0 := ap.z0 }

private lemma listMax_map_toLib (f : StrongDirac.HullCert.AffPencil → ℤ) (l : List AffPencil) :
    listMax (fun ap => f ap.toLib) l = StrongDirac.HullCert.listMax f (l.map AffPencil.toLib) := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest =>
    simp only [listMax, List.map_cons, StrongDirac.HullCert.listMax, listMax_map_toLib f (b :: rest)]

private lemma candSigmas_eq_lib (M : ℕ) (aps : List AffPencil) (c : ℤ) :
    candSigmas M aps c = StrongDirac.HullCert.candSigmas M (aps.map AffPencil.toLib) c := by
  unfold candSigmas StrongDirac.HullCert.candSigmas
  rw [List.flatMap_map]
  rfl

private lemma activeList_eq_lib (M : ℕ) (aps : List AffPencil) (c : ℤ) :
    (activeList M aps c).map (fun e => (e.1, e.2.map AffPencil.toLib)) =
      StrongDirac.HullCert.activeList M (aps.map AffPencil.toLib) c := by
  unfold activeList StrongDirac.HullCert.activeList
  rw [← candSigmas_eq_lib]
  induction candSigmas M aps c with
  | nil => rfl
  | cons σ σs ih =>
    simp only [List.filterMap_cons]
    have hact : (aps.filter (fun ap => ap.isActive c σ)).map AffPencil.toLib =
        (aps.map AffPencil.toLib).filter
          (fun ap => StrongDirac.HullCert.AffPencil.isActive ap c σ) := by
      rw [List.filter_map]; rfl
    rw [← hact, List.isEmpty_map]
    cases (aps.filter (fun ap => ap.isActive c σ)).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
    · simp only [↓reduceIte, ih]

private lemma hullSum_eq_lib (M : ℕ) (aps : List AffPencil) (c0 c t : ℤ) :
    hullSum M (activeList M aps c0) c t =
      StrongDirac.HullCert.hullSum M
        (StrongDirac.HullCert.activeList M (aps.map AffPencil.toLib) c0) c t := by
  rw [← activeList_eq_lib]
  unfold hullSum StrongDirac.HullCert.hullSum
  rw [List.foldl_map]
  congr 1
  funext acc entry
  dsimp only
  rw [← listMax_map_toLib (StrongDirac.HullCert.hiTerm M entry.1 c t),
      ← listMax_map_toLib (StrongDirac.HullCert.loTerm M entry.1 c t)]
  rfl

private lemma slopeSum_eq_lib (M : ℕ) (aps : List AffPencil) (c0 Δc Δt : ℤ) :
    slopeSum M (activeList M aps c0) Δc Δt =
      StrongDirac.HullCert.slopeSum M
        (StrongDirac.HullCert.activeList M (aps.map AffPencil.toLib) c0) Δc Δt := by
  rw [← activeList_eq_lib]
  unfold slopeSum StrongDirac.HullCert.slopeSum
  rw [List.foldl_map]
  congr 1
  funext acc entry
  dsimp only
  rw [← listMax_map_toLib (fun ap => (ap.lc * Δc + ap.ht * Δt) / (M : ℤ)),
      ← listMax_map_toLib (fun ap => (ap.ht * Δt - ap.lc * Δc) / (M : ℤ))]
  rfl

private lemma checkC0_eq_lib (M : ℕ) (aps : List AffPencil)
    (TB1 TB0 Qc Qt N1 N0 A1 : ℕ) (c0 : ℤ) :
    checkC0 M aps TB1 TB0 Qc Qt N1 N0 A1 c0 =
      StrongDirac.HullCert.checkC0 M (aps.map AffPencil.toLib) TB1 TB0 Qc Qt N1 N0 A1 c0 := by
  unfold checkC0 StrongDirac.HullCert.checkC0
  simp only [slopeSum_eq_lib, hullSum_eq_lib]
  rfl

private lemma certifyHeader_eq_lib (q0 : ℤ) (Lam : ℕ) (pencils : List Pencil)
    (rho0 TB1 TB0 Qc Qt : ℕ) :
    certifyHeader q0 Lam pencils rho0 TB1 TB0 Qc Qt =
      StrongDirac.HullCert.certifyHeader q0 Lam (pencils.map Pencil.toLib)
        rho0 TB1 TB0 Qc Qt := by
  unfold certifyHeader StrongDirac.HullCert.certifyHeader
  dsimp only
  rw [List.all_map]
  rfl

private lemma certifyTarget_eq_lib (q0 : ℤ) (Lam : ℕ) (pencils : List Pencil)
    (rho0 TB1 TB0 Qc Qt N1 N0 : ℕ) :
    certifyTarget q0 Lam pencils rho0 TB1 TB0 Qc Qt N1 N0 =
      StrongDirac.HullCert.certifyTarget q0 Lam (pencils.map Pencil.toLib)
        rho0 TB1 TB0 Qc Qt N1 N0 := by
  unfold certifyTarget StrongDirac.HullCert.certifyTarget
  dsimp only
  rw [certifyHeader_eq_lib]
  have hmap : (pencils.map (Pencil.toAff q0 Lam)).map AffPencil.toLib =
      (pencils.map Pencil.toLib).map (StrongDirac.HullCert.Pencil.toAff q0 Lam) := by
    rw [List.map_map, List.map_map]
    rfl
  congr 1
  congr 1
  funext j
  rw [checkC0_eq_lib, hmap]

/-! ### Earlier v2 Compared Euclidean Theorems (Preserved Unchanged) -/

theorem dirac_counterexample_all_ge_8 (n : ℕ) (hn : 8 ≤ n) :
    ∃ P : Finset (ℝ × ℝ),
      P.card = n ∧ NonCollinearR2 P ∧ ∀ a ∈ P, lineCountR2 P a ≤ n / 2 :=
  StrongDirac.TightnessAndMod12.dirac_counterexample_all_ge_8 n hn

theorem dirac_counterexample_all_odd_ge_9 (n : ℕ) (hn : 9 ≤ n) (hodd : Odd n) :
    ∃ P : Finset (ℝ × ℝ),
      P.card = n ∧ NonCollinearR2 P ∧ ∀ a ∈ P, lineCountR2 P a ≤ (n - 1) / 2 :=
  StrongDirac.TightnessAndMod12.dirac_counterexample_all_odd_ge_9 n hn hodd

theorem familyA_deficit_five_halves (s : ℕ) :
    ∃ P : Finset (ℝ × ℝ),
      P.card = 60 * s + 53 ∧
      NonCollinearR2 P ∧
      (∀ a ∈ P, lineCountR2 P a ≤ 30 * s + 24) ∧
      (∃ a ∈ P, lineCountR2 P a = 30 * s + 24) :=
  StrongDirac.R17.r17_2_1_familyA_euclidean s

theorem familyB_deficit_five_halves (s : ℕ) :
    ∃ P : Finset (ℝ × ℝ),
      P.card = 60 * s + 69 ∧
      NonCollinearR2 P ∧
      (∀ a ∈ P, lineCountR2 P a ≤ 30 * s + 32) ∧
      (∃ a ∈ P, lineCountR2 P a = 30 * s + 32) :=
  StrongDirac.R17.r17_2_1_familyB_euclidean s

theorem familyC_deficit_five_halves {s : ℕ} (hs : 1 ≤ s) :
    ∃ P : Finset (ℝ × ℝ),
      P.card = 60 * s + 61 ∧
      NonCollinearR2 P ∧
      (∀ a ∈ P, lineCountR2 P a ≤ 30 * s + 28) ∧
      (∃ a ∈ P, lineCountR2 P a = 30 * s + 28) :=
  StrongDirac.TightnessAndMod12.r17_2_3_familyC_euclidean hs

theorem refutes_grunbaum_2010 (s : ℕ) :
    (∃ P : Finset (ℝ × ℝ), P.card = 60 * s + 53 ∧ NonCollinearR2 P ∧
      ∀ a ∈ P, lineCountR2 P a ≤ grunbaumVal P.card - 2) ∧
    (∃ P : Finset (ℝ × ℝ), P.card = 60 * s + 52 ∧ NonCollinearR2 P ∧
      ∀ a ∈ P, lineCountR2 P a ≤ grunbaumVal P.card - 2) ∧
    (∃ P : Finset (ℝ × ℝ), P.card = 60 * s + 69 ∧ NonCollinearR2 P ∧
      ∀ a ∈ P, lineCountR2 P a ≤ grunbaumVal P.card - 2) ∧
    (∃ P : Finset (ℝ × ℝ), P.card = 60 * s + 68 ∧ NonCollinearR2 P ∧
      ∀ a ∈ P, lineCountR2 P a ≤ grunbaumVal P.card - 2) :=
  StrongDirac.R17.r17_2_1_refutes_grunbaum s

/-! ### All 7 Main Results of the Companion Paper -/

theorem thm_half :
    (∀ n : ℕ, 8 ≤ n →
      ∃ P : Finset (ℝ × ℝ),
        P.card = n ∧ NonCollinearR2 P ∧ ∀ a ∈ P, lineCountR2 P a ≤ n / 2) ∧
    (∀ j : ℕ, 2 ≤ j →
      ∃ P : Finset (ℝ × ℝ),
        IsRationalSet P ∧
        P.card = 12 * j + 11 ∧
        NonCollinearR2 P ∧
        (∀ a ∈ P, lineCountR2 P a ≤ 6 * j + 5) ∧
        (∃ a ∈ P, lineCountR2 P a = 6 * j + 5)) :=
  StrongDirac.ExactEqualities.thm_half

theorem thm_knights :
    (∀ n : ℕ, 68 ≤ n →
      (n % 60 = 0 ∨ n % 60 = 1 ∨ n % 60 = 8 ∨ n % 60 = 9 ∨ n % 60 = 52 ∨ n % 60 = 53) →
      ∃ P : Finset (ℝ × ℝ),
        IsRationalSet P ∧ P.card = n ∧ NonCollinearR2 P ∧
        (∀ a ∈ P, lineCountR2 P a ≤ grunbaumVal n - 2) ∧
        (∃ a ∈ P, lineCountR2 P a = grunbaumVal n - 2)) ∧
    (∀ n : ℕ, 124 ≤ n →
      (n % 60 = 4 ∨ n % 60 = 5 ∨ n % 60 = 44 ∨ n % 60 = 45 ∨ n % 60 = 48 ∨ n % 60 = 49) →
      ∃ P : Finset (ℝ × ℝ),
        IsRationalSet P ∧ P.card = n ∧ NonCollinearR2 P ∧
        (∀ a ∈ P, lineCountR2 P a ≤ grunbaumVal n - 1) ∧
        (∃ a ∈ P, lineCountR2 P a = grunbaumVal n - 1)) :=
  StrongDirac.ExactEqualities.thm_knights

theorem familyA_odd_rational_exact (s : ℕ) :
    ∃ P : Finset (ℝ × ℝ),
      IsRationalSet P ∧ P.card = 60 * s + 53 ∧ NonCollinearR2 P ∧
      (∀ a ∈ P, lineCountR2 P a ≤ 30 * s + 24) ∧
      (∃ a ∈ P, lineCountR2 P a = 30 * s + 24) :=
  StrongDirac.ExactEqualities.familyA_odd_rational_exact s

theorem exists_rational_euclidean_embedding (X : Finset Pt) (hX : Proper X) :
    ∃ φ : Pt → ℝ × ℝ,
      (∀ p ∈ X, IsRationalPt (φ p)) ∧
      Set.InjOn φ X ∧
      (X.image φ).card = X.card ∧
      (NonCollinear X → NonCollinearR2 (X.image φ)) ∧
      (∀ p ∈ X, lineCountR2 (X.image φ) (φ p) = projLineCount X p) :=
  StrongDirac.ExactEqualities.exists_rational_euclidean_embedding X hX

def Kval (j : ℕ) : ℤ := 2 * (j : ℤ) + 2

def Jset (K : ℤ) : Finset ℤ :=
  (((Finset.Icc (-K) K).erase (K - 1)).erase (1 - K)).erase 1

def JZset (K : ℤ) : Finset ℤ :=
  ((Finset.Icc (-K) K).erase (K - 1)).erase (1 - K)

def Xpts (K : ℤ) : Finset Pt := (Jset K).image (fun c => (1, 0, -c))

def Ypts (K : ℤ) : Finset Pt := (Jset K).image (fun c => (0, 1, -c))

def Zpts (K : ℤ) : Finset Pt := (JZset K).image (fun c => (1, 1, -c))

def Mpts : Finset Pt := {(1, -1, 0), (1, 2, 0), (2, 1, 0), (0, 0, 1)}

def S_K (j : ℕ) : Finset Pt :=
  let K := Kval j
  Xpts K ∪ Ypts K ∪ Zpts K ∪ Mpts

theorem r15_2_1_S_K_tight {j : ℕ} (hj : 2 ≤ j) :
    Proper (S_K j) ∧
    (S_K j).card = 12 * j + 11 ∧
    NonCollinear (S_K j) ∧
    (∀ a ∈ S_K j, projLineCount (S_K j) a ≤ 6 * j + 5) ∧
    ((1, 0, -Kval j) ∈ S_K j ∧ projLineCount (S_K j) (1, 0, -Kval j) = 6 * j + 5) ∧
    (∃ φ : Pt → ℝ × ℝ,
      let P := (S_K j).image φ
      IsRationalSet P ∧
      P.card = 12 * j + 11 ∧
      NonCollinearR2 P ∧
      (∀ p ∈ S_K j, lineCountR2 P (φ p) = projLineCount (S_K j) p) ∧
      (∀ a ∈ P, lineCountR2 P a ≤ 6 * j + 5) ∧
      (∃ a ∈ P, lineCountR2 P a = 6 * j + 5)) := by
  have hK : 6 ≤ StrongDirac.R15.Kval j := by unfold StrongDirac.R15.Kval; omega
  have hmem : (1, 0, -Kval j) ∈ S_K j :=
    StrongDirac.R15.mem_S_K_iff.mpr
      (Or.inl ⟨StrongDirac.R15.Kval j, StrongDirac.R15.mem_Jset_iff.mpr (by omega), rfl⟩)
  have hprop : Proper (S_K j) := StrongDirac.R15.S_K_proper j
  have hcard : (S_K j).card = 12 * j + 11 := StrongDirac.R15.S_K_card hj
  have hnc : NonCollinear (S_K j) := StrongDirac.R15.S_K_nonCollinear hj
  have hle : ∀ a ∈ S_K j, projLineCount (S_K j) a ≤ 6 * j + 5 := StrongDirac.R15.S_K_lineCount_le hj
  have htop : projLineCount (S_K j) (1, 0, -Kval j) = 6 * j + 5 :=
    StrongDirac.TightnessAndMod12.S_K_top_lineCount hj
  refine ⟨hprop, hcard, hnc, hle, ⟨hmem, htop⟩, ?_⟩
  rcases StrongDirac.ExactEqualities.exists_rational_euclidean_embedding (S_K j) hprop with
    ⟨φ, hrat, _, hφcard, hφnc, hφcnt⟩
  refine ⟨φ, ?_, hφcard.trans hcard, hφnc hnc, hφcnt, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    exact hrat p hp
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    exact (hφcnt p hp).trans_le (hle p hp)
  · refine ⟨φ (1, 0, -Kval j), Finset.mem_image_of_mem _ hmem, ?_⟩
    exact (hφcnt _ hmem).trans htop

theorem r15_2_1_rational_tight {j : ℕ} (hj : 2 ≤ j) :
    ∃ P : Finset (ℝ × ℝ),
      IsRationalSet P ∧
      P.card = 12 * j + 11 ∧
      NonCollinearR2 P ∧
      (∀ a ∈ P, lineCountR2 P a ≤ 6 * j + 5) ∧
      (∃ a ∈ P, lineCountR2 P a = 6 * j + 5) :=
  StrongDirac.ExactEqualities.r15_2_1_rational_tight hj

theorem projLineCount_le_of_certifyTarget
    {q0 : ℤ} {Lam : ℕ} {pencils : List Pencil}
    {rho0 TB1 TB0 Qc Qt N1 N0 : ℕ}
    (hcert : certifyTarget q0 Lam pencils rho0 TB1 TB0 Qc Qt N1 N0 = true)
    {t : ℕ} {X : Finset Pt} (hX : Proper X)
    (hcover : ∀ x ∈ X, x.2.1 - q0 * x.1 = 0 ∨ ∃ P ∈ pencils, P.Mem t x)
    {c : ℤ} (hp : (1, q0, c) ∈ X)
    (hc0 : 0 ≤ c) (hc_hi : c ≤ ((TB1 * t + TB0 : ℕ) : ℤ))
    (hc_par : c % 2 = (rho0 : ℤ)) :
    projLineCount X (1, q0, c) ≤ 1 + N1 * t + N0 := by
  have hcert' : StrongDirac.HullCert.certifyTarget q0 Lam (pencils.map Pencil.toLib)
      rho0 TB1 TB0 Qc Qt N1 N0 = true := by
    rw [← certifyTarget_eq_lib]
    exact hcert
  have hcover' : ∀ x ∈ X, x.2.1 - q0 * x.1 = 0 ∨
      ∃ P ∈ pencils.map Pencil.toLib, StrongDirac.HullCert.Pencil.Mem P t x := by
    intro x hx
    cases hcover x hx with
    | inl h0 => exact Or.inl h0
    | inr hP =>
      exact Or.inr (Exists.elim hP fun P hPm =>
        ⟨P.toLib, List.mem_map.mpr ⟨P, hPm.1, rfl⟩, hPm.2⟩)
  exact StrongDirac.HullCert.projLineCount_le_of_certifyTarget
    hcert' hX hcover' hp hc0 hc_hi hc_par

theorem projLineCount_erase_eq_of_collinear {X : Finset Pt} (hX : Proper X)
    {p q r : Pt} (hp : p ∈ X) (hq : q ∈ X) (hr : r ∈ X)
    (hqp : q ≠ p) (hrp : r ≠ p) (hrq : r ≠ q) (hdet : det p q r = 0) :
    projLineCount (X.erase q) p = projLineCount X p :=
  StrongDirac.ExactEqualities.projLineCount_erase_eq_of_collinear
    hX hp hq hr hqp hrp hrq hdet

end StrongDiracChallenge
