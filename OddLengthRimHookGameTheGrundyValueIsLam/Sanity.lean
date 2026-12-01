/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddLengthRimHookGameTheGrundyValueIsLam

/-!
# Sanity theorems for the frozen specification (`Challenge.lean`)

Named theorems only (no `example`), zero `sorry`, standard axioms only.

1. Non-vacuity: for every `Challenge` theorem `∀ b₁ … bₙ, C`, the proposition
   `∃ b₁, …, ∃ bₙ, True` over every binder, hypotheses included.
2. Ground truth: for every custom definition, at least one affirmative
   theorem whose conclusion mentions it and at least one negative theorem
   rejecting a planted mutant.

Concrete diagrams are built with `YoungDiagram.ofRowLens`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace OddLengthRimHookGameTheGrundyValueIsLam

open SimpleGraph

/-! ## Non-vacuity of the `Challenge` theorems -/

theorem isSpragueGrundyFunction_iff_eq_grundyFormula_nonvacuous :
    ∃ t : ℕ, ∃ _ht : 2 ≤ t, ∃ _hte : Even t,
      ∃ _g : YoungDiagram → ℕ, True :=
  ⟨2, le_rfl, even_two, fun _ => 0, trivial⟩

theorem isPPosition_iff_nonvacuous :
    ∃ t : ℕ, ∃ _ht : 2 ≤ t, ∃ _hte : Even t, ∃ _μ : YoungDiagram, True :=
  ⟨2, le_rfl, even_two, ⊥, trivial⟩

theorem example_two_two_nonvacuous :
    ∃ μ : YoungDiagram, ∃ ν₁ : YoungDiagram, ∃ ν₂ : YoungDiagram,
      ∃ _hμ : μ.rowLens = [2, 2], ∃ _h₁ : ν₁.rowLens = [2, 1],
        ∃ _h₂ : ν₂.rowLens = [2], True :=
  ⟨YoungDiagram.ofRowLens [2, 2] (by decide),
    YoungDiagram.ofRowLens [2, 1] (by decide),
    YoungDiagram.ofRowLens [2] (by decide),
    YoungDiagram.rowLens_ofRowLens_eq_self (by decide),
    YoungDiagram.rowLens_ofRowLens_eq_self (by decide),
    YoungDiagram.rowLens_ofRowLens_eq_self (by decide), trivial⟩

/-! ## `gridGraph` -/

theorem gridGraph_adj_right : gridGraph.Adj (0, 0) (0, 1) := by
  simp [gridGraph, boxProd_adj, hasse_adj, Nat.covBy_iff_add_one_eq]

theorem gridGraph_adj_down : gridGraph.Adj (0, 0) (1, 0) := by
  simp [gridGraph, boxProd_adj, hasse_adj, Nat.covBy_iff_add_one_eq]

/-- Mutant rejected: diagonal neighbours are not adjacent. -/
theorem not_gridGraph_adj_diagonal : ¬ gridGraph.Adj (0, 1) (1, 0) := by
  simp [gridGraph, boxProd_adj, hasse_adj, Nat.covBy_iff_add_one_eq]

/-- Mutant rejected: cells two apart in a row are not adjacent. -/
theorem not_gridGraph_adj_gap : ¬ gridGraph.Adj (0, 0) (0, 2) := by
  simp [gridGraph, boxProd_adj, hasse_adj, Nat.covBy_iff_add_one_eq]

/-! ## `NoTwoByTwo` -/

theorem noTwoByTwo_domino : NoTwoByTwo {(0, 0), (0, 1)} := by
  rintro i j ⟨-, -, h, -⟩
  simp at h

/-- Mutant rejected: a `2 × 2` square. -/
theorem not_noTwoByTwo_square :
    ¬ NoTwoByTwo {(0, 0), (0, 1), (1, 0), (1, 1)} := by
  intro h
  exact h 0 0 (by decide)

/-! ## `IsAllowedLength` -/

theorem isAllowedLength_two_three : IsAllowedLength 2 3 := by
  unfold IsAllowedLength; decide

theorem isAllowedLength_four_four : IsAllowedLength 4 4 := by
  unfold IsAllowedLength; decide

/-- Ground truth from the charter: for `t = 2` the allowed lengths are
exactly `S = {1, 2, 3}`. -/
theorem isAllowedLength_two_iff (h : ℕ) :
    IsAllowedLength 2 h ↔ h = 1 ∨ h = 2 ∨ h = 3 := by
  simp only [IsAllowedLength, Nat.odd_iff]
  omega

/-- Mutant rejected: `t + 2` is too long. -/
theorem not_isAllowedLength_two_four : ¬ IsAllowedLength 2 4 := by
  unfold IsAllowedLength; decide

/-- Mutant rejected: an even length other than `t`. -/
theorem not_isAllowedLength_four_two : ¬ IsAllowedLength 4 2 := by
  unfold IsAllowedLength; decide

/-- Mutant rejected: length `0`. -/
theorem not_isAllowedLength_four_zero : ¬ IsAllowedLength 4 0 := by
  unfold IsAllowedLength; decide

/-! ## `hookLength` -/

theorem sanity_hookLength_two_two_corner :
    hookLength (YoungDiagram.ofRowLens [2, 2] (by decide)) (0, 0) = 3 := by
  decide

theorem hookLength_three_one_corner :
    hookLength (YoungDiagram.ofRowLens [3, 1] (by decide)) (0, 0) = 4 := by
  decide

/-- Mutant rejected: arm-only (or leg-only) counting would give `2`. -/
theorem hookLength_two_two_corner_ne_two :
    hookLength (YoungDiagram.ofRowLens [2, 2] (by decide)) (0, 0) ≠ 2 := by
  decide

/-! ## `tWeight` -/

theorem sanity_tWeight_two_two_two :
    tWeight 2 (YoungDiagram.ofRowLens [2, 2] (by decide)) = 2 := by
  decide

/-- Mutant rejected: the weight of `(2, 2)` at `t = 2` is not `0`. -/
theorem tWeight_two_two_two_ne_zero :
    tWeight 2 (YoungDiagram.ofRowLens [2, 2] (by decide)) ≠ 0 := by
  decide

/-! ## `grundyFormula` -/

theorem sanity_grundyFormula_two_two_two :
    grundyFormula 2 (YoungDiagram.ofRowLens [2, 2] (by decide)) = 0 := by
  decide

theorem grundyFormula_two_two_one :
    grundyFormula 2 (YoungDiagram.ofRowLens [2, 1] (by decide)) = 1 := by
  decide

theorem grundyFormula_two_two :
    grundyFormula 2 (YoungDiagram.ofRowLens [2] (by decide)) = 2 := by
  decide

/-- Mutant rejected: the formula is not `|μ| mod 2` alone. -/
theorem grundyFormula_two_two_ne_zero :
    grundyFormula 2 (YoungDiagram.ofRowLens [2] (by decide)) ≠ 0 := by
  decide

/-! ## `IsMex` -/

theorem isMex_zero_one : IsMex {0, 1} 2 := by
  refine ⟨by simp, fun k hk => ?_⟩
  match k, hk with
  | 0, _ => simp
  | 1, _ => simp

theorem isMex_empty : IsMex ∅ 0 :=
  ⟨Set.notMem_empty 0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

/-- Mutant rejected: `2` is in the set. -/
theorem not_isMex_mem : ¬ IsMex {0, 1, 2} 2 := fun h => h.1 (by simp)

/-- Mutant rejected: `0` is missing, so `2` is not the mex. -/
theorem not_isMex_gap : ¬ IsMex {1} 2 := fun h => by
  simpa using h.2 0 (by decide)

/-! ## `IsRimHookRemoval` -/

/-- A single cell is a rim hook. -/
theorem isRimHookRemoval_one_bot :
    IsRimHookRemoval (YoungDiagram.ofRowLens [1] (by decide)) ⊥ := by
  have hcells : (YoungDiagram.ofRowLens [1] (by decide)).cells = {(0, 0)} := by
    decide
  refine ⟨?_, ?_, ?_⟩
  · rw [bot_lt_iff_ne_bot]
    intro h
    have := congrArg YoungDiagram.cells h
    rw [hcells, YoungDiagram.cells_bot] at this
    exact Finset.singleton_ne_empty _ this
  · rw [YoungDiagram.cells_bot, Finset.sdiff_empty, hcells]
    rw [connected_iff]
    refine ⟨fun u v => ?_, ⟨⟨(0, 0), by simp⟩⟩⟩
    have hu := u.2
    have hv := v.2
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    have huv : u = v := Subtype.ext (hu.trans hv.symm)
    exact huv ▸ Reachable.refl _
  · rw [YoungDiagram.cells_bot, Finset.sdiff_empty, hcells]
    rintro i j ⟨-, -, h, -⟩
    simp at h

/-- Mutant rejected: a `2 × 2` square is not a rim hook. -/
theorem not_isRimHookRemoval_square :
    ¬ IsRimHookRemoval (YoungDiagram.ofRowLens [2, 2] (by decide)) ⊥ := by
  rintro ⟨-, -, h⟩
  rw [YoungDiagram.cells_bot, Finset.sdiff_empty] at h
  exact h 0 0 (by decide)

/-- Mutant rejected: the disconnected skew shape `(2, 1) / (1)` (two cells
touching only at a corner) is not a rim hook. -/
theorem not_isRimHookRemoval_disconnected :
    ¬ IsRimHookRemoval (YoungDiagram.ofRowLens [2, 1] (by decide))
        (YoungDiagram.ofRowLens [1] (by decide)) := by
  have hsd : (YoungDiagram.ofRowLens [2, 1] (by decide)).cells \
      (YoungDiagram.ofRowLens [1] (by decide)).cells = {(0, 1), (1, 0)} := by
    decide
  rintro ⟨-, hc, -⟩
  rw [hsd] at hc
  have hbot :
      gridGraph.induce (↑({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) =
        ⊥ := by
    ext x y
    simp only [comap_adj, Function.Embedding.subtype_apply, bot_adj,
      iff_false]
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [gridGraph, boxProd_adj, hasse_adj, Nat.covBy_iff_add_one_eq]
  rw [hbot] at hc
  have hr := hc.preconnected ⟨(0, 1), by simp⟩ ⟨(1, 0), by simp⟩
  rw [reachable_bot] at hr
  simp at hr

/-! ## `IsMove` -/

theorem isMove_one_bot :
    IsMove 2 (YoungDiagram.ofRowLens [1] (by decide)) ⊥ := by
  have hcells : (YoungDiagram.ofRowLens [1] (by decide)).cells = {(0, 0)} := by
    decide
  refine ⟨isRimHookRemoval_one_bot, ?_⟩
  rw [YoungDiagram.cells_bot, Finset.sdiff_empty, hcells]
  unfold IsAllowedLength; decide

/-- Mutant rejected: a length-`2` strip is not allowed when `t = 4`. -/
theorem not_isMove_four_domino :
    ¬ IsMove 4 (YoungDiagram.ofRowLens [2] (by decide)) ⊥ := by
  rintro ⟨-, h⟩
  rw [YoungDiagram.cells_bot, Finset.sdiff_empty] at h
  revert h
  unfold IsAllowedLength
  decide

theorem not_isMove_bot (t : ℕ) (ν : YoungDiagram) : ¬ IsMove t ⊥ ν :=
  fun h => not_lt_bot h.1.1

/-! ## `IsPPosition` and `IsNPosition` -/

theorem isPPosition_bot (t : ℕ) : IsPPosition t ⊥ :=
  fun _ _ hP _ => hP ⊥ fun ν h => absurd h (not_isMove_bot t ν)

/-- Mutant rejected: the empty diagram (no legal move) is not an
N-position. -/
theorem not_isNPosition_bot (t : ℕ) : ¬ IsNPosition t ⊥ := by
  intro h
  obtain ⟨ν, hν⟩ := h (fun _ => True) (fun κ => ∃ ν, IsMove t κ ν)
    (fun _ _ => trivial) (fun κ ν hκν _ => ⟨ν, hκν⟩)
  exact not_isMove_bot t ν hν

theorem isNPosition_one :
    IsNPosition 2 (YoungDiagram.ofRowLens [1] (by decide)) :=
  fun _ _ hP hN => hN _ ⊥ isMove_one_bot
    (hP ⊥ fun ν h => absurd h (not_isMove_bot 2 ν))

/-- Mutant rejected: a single cell is not a P-position. -/
theorem not_isPPosition_one :
    ¬ IsPPosition 2 (YoungDiagram.ofRowLens [1] (by decide)) := by
  intro h
  refine h (fun κ => κ ≠ YoungDiagram.ofRowLens [1] (by decide))
    (fun κ => κ ≠ ⊥) ?_ ?_ rfl
  · rintro κ hκ rfl
    exact hκ ⊥ isMove_one_bot rfl
  · rintro κ ν hκν - rfl
    exact not_isMove_bot 2 ν hκν

/-! ## `IsSpragueGrundyFunction` -/

/-- Ground truth: the recursion at every position is exactly the
definition. -/
theorem isSpragueGrundyFunction_of_forall_isMex (t : ℕ)
    (g : YoungDiagram → ℕ)
    (h : ∀ μ, IsMex {n | ∃ ν, IsMove t μ ν ∧ g ν = n} (g μ)) :
    IsSpragueGrundyFunction t g :=
  h

/-- Ground truth: any Sprague–Grundy function vanishes on the empty diagram
and is `1` on a single cell. -/
theorem isSpragueGrundyFunction_values (g : YoungDiagram → ℕ)
    (hg : IsSpragueGrundyFunction 2 g) :
    g ⊥ = 0 ∧ g (YoungDiagram.ofRowLens [1] (by decide)) = 1 := by
  have hcells : (YoungDiagram.ofRowLens [1] (by decide)).cells = {(0, 0)} := by
    decide
  have h0 : g ⊥ = 0 := by
    by_contra hne
    obtain ⟨ν, hν, -⟩ := (hg ⊥).2 0 (Nat.pos_of_ne_zero hne)
    exact not_isMove_bot 2 ν hν
  refine ⟨h0, ?_⟩
  have h1 := hg (YoungDiagram.ofRowLens [1] (by decide))
  have hne : g (YoungDiagram.ofRowLens [1] (by decide)) ≠ 0 := fun h =>
    h1.1 ⟨⊥, isMove_one_bot, h0.trans h.symm⟩
  by_contra hne1
  obtain ⟨ν, hν, hν1⟩ := h1.2 1 (by omega)
  -- Every option of a single cell is `⊥`, of value `0`.
  have hsub : ν.cells ⊆ ∅ := by
    intro c hc
    have hle := hν.1.1.le
    have hc1 : c ∈ (YoungDiagram.ofRowLens [1] (by decide)).cells :=
      YoungDiagram.cells_subset_iff.2 hle hc
    rw [hcells, Finset.mem_singleton] at hc1
    subst hc1
    have hconn := hν.1.2.1
    obtain ⟨⟨d, hd⟩⟩ := hconn.nonempty
    rw [hcells] at hd
    simp only [Finset.coe_sdiff, Finset.coe_singleton, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_coe] at hd
    exact absurd (hd.1 ▸ hc) hd.2
  have hνb : ν = ⊥ := by
    apply le_bot_iff.1
    rw [← YoungDiagram.cells_subset_iff, YoungDiagram.cells_bot]
    exact hsub
  rw [hνb, h0] at hν1
  exact absurd hν1 (by decide)

/-- Mutant rejected: the constant-zero function is not a Sprague–Grundy
function (a single cell has an option of value `0`). -/
theorem not_isSpragueGrundyFunction_zero :
    ¬ IsSpragueGrundyFunction 2 (fun _ => 0) := by
  intro h
  exact (h (YoungDiagram.ofRowLens [1] (by decide))).1
    ⟨⊥, isMove_one_bot, rfl⟩

end OddLengthRimHookGameTheGrundyValueIsLam

end
