/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Group.Nat.Even

/-!
# Definitions of the odd-length rim-hook game (verbatim copy of `Challenge.lean`)

This module repeats, character for character, the definitions of the frozen
specification `Challenge.lean` (without its theorem statements), so that the proof
modules can use them without importing `Challenge.lean` (whose theorems are
placeholders). Generated and checked by AI systems.
-/

@[expose] public section

namespace OddLengthRimHookGameTheGrundyValueIsLam

open SimpleGraph

/-- The square-grid graph on `ℕ × ℕ`: two cells are adjacent exactly when
they share an edge (box product of the path graph `hasse ℕ` with itself). -/
abbrev gridGraph : SimpleGraph (ℕ × ℕ) :=
  (hasse ℕ).boxProd (hasse ℕ)

/-- The finite cell set `S` contains no `2 × 2` square of cells. -/
def NoTwoByTwo (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ i j : ℕ,
    ¬ ((i, j) ∈ S ∧ (i, j + 1) ∈ S ∧ (i + 1, j) ∈ S ∧ (i + 1, j + 1) ∈ S)

/-- `ν` is obtained from `μ` by removing a rim hook (border strip): `ν` is a
proper sub-diagram of `μ` and the skew shape `μ / ν` is edge-connected
(hence nonempty) and contains no `2 × 2` square. -/
def IsRimHookRemoval (μ ν : YoungDiagram) : Prop :=
  ν < μ ∧
    (gridGraph.induce (↑(μ.cells \ ν.cells) : Set (ℕ × ℕ))).Connected ∧
    NoTwoByTwo (μ.cells \ ν.cells)

/-- The allowed rim-hook lengths for parameter `t`: odd and at most `t + 1`,
or exactly `t`. -/
def IsAllowedLength (t h : ℕ) : Prop :=
  (Odd h ∧ h ≤ t + 1) ∨ h = t

/-- A legal move of the game with parameter `t`: remove from `μ` a rim hook
of allowed length, leaving `ν`. -/
def IsMove (t : ℕ) (μ ν : YoungDiagram) : Prop :=
  IsRimHookRemoval μ ν ∧ IsAllowedLength t (μ.cells \ ν.cells).card

/-- The hook length of cell `c = (i, j)` in `μ`: the number of cells of `μ`
in row `i` at or right of column `j` (arm plus the cell itself) plus the
number of cells of `μ` in column `j` strictly below row `i` (leg). Only
meaningful for `c ∈ μ`. -/
def hookLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (μ.cells.filter (fun d => d.1 = c.1 ∧ c.2 ≤ d.2)).card +
    (μ.cells.filter (fun d => d.2 = c.2 ∧ c.1 < d.1)).card

/-- The `t`-weight `w` of `μ`: the number of cells of `μ` whose hook length
is divisible by `t`. -/
def tWeight (t : ℕ) (μ : YoungDiagram) : ℕ :=
  (μ.cells.filter (fun c => t ∣ hookLength μ c)).card

/-- The claimed Grundy value `(|μ| mod 2) + 2 * (w mod 2)`. -/
def grundyFormula (t : ℕ) (μ : YoungDiagram) : ℕ :=
  μ.card % 2 + 2 * (tWeight t μ % 2)

/-- `m` is the minimum excludant of `s`: `m ∉ s` and every smaller natural
number lies in `s`. -/
def IsMex (s : Set ℕ) (m : ℕ) : Prop :=
  m ∉ s ∧ ∀ k : ℕ, k < m → k ∈ s

/-- `g` satisfies the Sprague–Grundy recursion of the game with parameter
`t`: for every position `μ`, `g μ` is the mex of the values of the
positions reachable in one legal move. -/
def IsSpragueGrundyFunction (t : ℕ) (g : YoungDiagram → ℕ) : Prop :=
  ∀ μ : YoungDiagram, IsMex {n | ∃ ν, IsMove t μ ν ∧ g ν = n} (g μ)

/-- `μ` is a P-position of the game with parameter `t` (the player to move
loses under normal play, i.e. a second-player win). The pair
(P-positions, N-positions) is the least pair of predicates closed under the
normal-play rules
* if every legal move from `μ` leads to an N-position, `μ` is a P-position
  (in particular a position with no legal move is a P-position);
* if some legal move from `μ` leads to a P-position, `μ` is an N-position;
written here as the intersection of all closed pairs `(P, N)`. -/
def IsPPosition (t : ℕ) (μ : YoungDiagram) : Prop :=
  ∀ P N : YoungDiagram → Prop,
    (∀ κ : YoungDiagram, (∀ ν : YoungDiagram, IsMove t κ ν → N ν) → P κ) →
      (∀ κ ν : YoungDiagram, IsMove t κ ν → P ν → N κ) → P μ

/-- `μ` is an N-position of the game with parameter `t` (the player to move
wins under normal play); see `IsPPosition` for the least-closed-pair
definition. -/
def IsNPosition (t : ℕ) (μ : YoungDiagram) : Prop :=
  ∀ P N : YoungDiagram → Prop,
    (∀ κ : YoungDiagram, (∀ ν : YoungDiagram, IsMove t κ ν → N ν) → P κ) →
      (∀ κ ν : YoungDiagram, IsMove t κ ν → P ν → N κ) → N μ

end OddLengthRimHookGameTheGrundyValueIsLam

end
