/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib

/-!
# Bead sets (Maya diagrams) and the weight `wt`

A partition with at most `N` rows is encoded by its set of `N` beta-numbers
(beads) `X ⊆ ℕ`; non-beads are gaps. A cell of the partition corresponds to a
pair (bead `x`, gap `y < x`), its hook length being `x - y`; removing a rim
hook of length `h` moves a bead from `x` to the gap `x - h`.

This module only holds definitions shared by `Abacus.lean` (combinatorics of
bead sets) and `Bridge.lean` (Young diagrams to bead sets).
Generated and checked by AI systems.
-/

@[expose] public section

namespace OddLengthRimHookGameTheGrundyValueIsLam.Bead

/-- The (bead, gap) pairs of `X`: `x ∈ X`, `y < x`, `y ∉ X`. -/
def gapPairs (X : Finset ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ Finset.range (X.sup id)).filter (fun p => p.2 < p.1 ∧ p.2 ∉ X)

/-- The number of (bead, gap) pairs whose distance is divisible by `t`. -/
def wt (t : ℕ) (X : Finset ℕ) : ℕ :=
  ((gapPairs X).filter (fun p => t ∣ p.1 - p.2)).card

/-- Move the bead at `x` down by `h` (to `x - h`). -/
def move (X : Finset ℕ) (x h : ℕ) : Finset ℕ :=
  insert (x - h) (X.erase x)

/-- The number of beads on runner `r` (positions `≡ r mod t`). -/
def runnerCount (t : ℕ) (X : Finset ℕ) (r : ℕ) : ℕ :=
  (X.filter (fun y => y % t = r)).card

/-- `φ(y) = (level of y) + (number of beads on the runner of y)`. -/
def phi (t : ℕ) (X : Finset ℕ) (y : ℕ) : ℕ :=
  y / t + runnerCount t X (y % t)

/-- `Y` is obtained from `X` by moving one bead down by `h > 0` into a gap. -/
def IsBeadMove (X Y : Finset ℕ) (h : ℕ) : Prop :=
  ∃ x ∈ X, 0 < h ∧ h ≤ x ∧ x - h ∉ X ∧ Y = move X x h

end OddLengthRimHookGameTheGrundyValueIsLam.Bead

end
