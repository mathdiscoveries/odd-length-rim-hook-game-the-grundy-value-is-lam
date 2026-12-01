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
# Palomar Challenge: Odd-length rim-hook game

Fix an even `t ≥ 2`. Two players alternately remove from a Young diagram a
rim hook (border strip) of length odd and `≤ t + 1`, or `t`; normal play.
Main results: `g` satisfies the mex recursion iff `g μ = (|μ| mod 2) + 2*(w_t μ mod 2)`,
and `μ` is a P-position iff `|μ|` and `w_t μ` are even, plus the `(2, 2)` example at `t = 2`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace OddLengthRimHookGameTheGrundyValueIsLam

open SimpleGraph

/-- The square-grid graph on `ℕ × ℕ`: two cells are adjacent iff they share an edge. -/
abbrev gridGraph : SimpleGraph (ℕ × ℕ) :=
  (hasse ℕ).boxProd (hasse ℕ)

/-- The finite cell set `S` contains no `2 × 2` square of cells. -/
def NoTwoByTwo (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ i j : ℕ,
    ¬ ((i, j) ∈ S ∧ (i, j + 1) ∈ S ∧ (i + 1, j) ∈ S ∧ (i + 1, j + 1) ∈ S)

/-- `ν` is obtained from `μ` by removing a rim hook (border strip). -/
def IsRimHookRemoval (μ ν : YoungDiagram) : Prop :=
  ν < μ ∧
    (gridGraph.induce (↑(μ.cells \ ν.cells) : Set (ℕ × ℕ))).Connected ∧
    NoTwoByTwo (μ.cells \ ν.cells)

/-- Allowed rim-hook lengths for parameter `t`: odd and at most `t + 1`, or `t`. -/
def IsAllowedLength (t h : ℕ) : Prop :=
  (Odd h ∧ h ≤ t + 1) ∨ h = t

/-- A legal move with parameter `t`: remove a rim hook of allowed length. -/
def IsMove (t : ℕ) (μ ν : YoungDiagram) : Prop :=
  IsRimHookRemoval μ ν ∧ IsAllowedLength t (μ.cells \ ν.cells).card

/-- Hook length of cell `c = (i, j)` in `μ`: arm plus leg plus one. -/
def hookLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (μ.cells.filter (fun d => d.1 = c.1 ∧ c.2 ≤ d.2)).card +
    (μ.cells.filter (fun d => d.2 = c.2 ∧ c.1 < d.1)).card

/-- The `t`-weight `w_t(μ)`: number of cells whose hook length is divisible by `t`. -/
def tWeight (t : ℕ) (μ : YoungDiagram) : ℕ :=
  (μ.cells.filter (fun c => t ∣ hookLength μ c)).card

/-- The claimed Grundy value `(|μ| mod 2) + 2 * (w_t(μ) mod 2)`. -/
def grundyFormula (t : ℕ) (μ : YoungDiagram) : ℕ :=
  μ.card % 2 + 2 * (tWeight t μ % 2)

/-- `m` is the minimum excludant of `s`. -/
def IsMex (s : Set ℕ) (m : ℕ) : Prop :=
  m ∉ s ∧ ∀ k : ℕ, k < m → k ∈ s

/-- `g` satisfies the Sprague–Grundy mex recursion at parameter `t`. -/
def IsSpragueGrundyFunction (t : ℕ) (g : YoungDiagram → ℕ) : Prop :=
  ∀ μ : YoungDiagram, IsMex {n | ∃ ν, IsMove t μ ν ∧ g ν = n} (g μ)

/-- `μ` is a P-position (second-player win) under normal play: P-component of the
least pair `(P, N)` closed under the normal-play rules. -/
def IsPPosition (t : ℕ) (μ : YoungDiagram) : Prop :=
  ∀ P N : YoungDiagram → Prop,
    (∀ κ : YoungDiagram, (∀ ν : YoungDiagram, IsMove t κ ν → N ν) → P κ) →
      (∀ κ ν : YoungDiagram, IsMove t κ ν → P ν → N κ) → P μ

/-- `μ` is an N-position (first-player win) under normal play: N-component of the
least closed pair `(P, N)`. -/
def IsNPosition (t : ℕ) (μ : YoungDiagram) : Prop :=
  ∀ P N : YoungDiagram → Prop,
    (∀ κ : YoungDiagram, (∀ ν : YoungDiagram, IsMove t κ ν → N ν) → P κ) →
      (∀ κ ν : YoungDiagram, IsMove t κ ν → P ν → N κ) → N μ

/-- **Theorem 1 (Value law).** For even `t ≥ 2`, `g` satisfies the Sprague–Grundy
recursion iff `g = grundyFormula t`. -/
theorem isSpragueGrundyFunction_iff_eq_grundyFormula (t : ℕ) (ht : 2 ≤ t)
    (hte : Even t) (g : YoungDiagram → ℕ) :
    IsSpragueGrundyFunction t g ↔ g = grundyFormula t :=
  sorry

/-- **Corollary 2 (Second-player wins).** For even `t ≥ 2`, `μ` is a P-position
iff `|μ|` and `tWeight t μ` are both even. -/
theorem isPPosition_iff (t : ℕ) (ht : 2 ≤ t) (hte : Even t)
    (μ : YoungDiagram) :
    IsPPosition t μ ↔ Even μ.card ∧ Even (tWeight t μ) :=
  sorry

/-- **Proposition 3 (Worked example, `t = 2`).** Hook lengths, size, `2`-weight,
P-position status, options `(2, 1)` and `(2)`, and Grundy values `0, 1, 2`. -/
theorem example_two_two (μ ν₁ ν₂ : YoungDiagram) (hμ : μ.rowLens = [2, 2])
    (h₁ : ν₁.rowLens = [2, 1]) (h₂ : ν₂.rowLens = [2]) :
    hookLength μ (0, 0) = 3 ∧ hookLength μ (0, 1) = 2 ∧
      hookLength μ (1, 0) = 2 ∧ hookLength μ (1, 1) = 1 ∧
      μ.card = 4 ∧ tWeight 2 μ = 2 ∧ IsPPosition 2 μ ∧
      IsMove 2 μ ν₁ ∧ IsMove 2 μ ν₂ ∧
      ∀ g : YoungDiagram → ℕ, IsSpragueGrundyFunction 2 g →
        g μ = 0 ∧ g ν₁ = 1 ∧ g ν₂ = 2 :=
  sorry

end OddLengthRimHookGameTheGrundyValueIsLam

end
