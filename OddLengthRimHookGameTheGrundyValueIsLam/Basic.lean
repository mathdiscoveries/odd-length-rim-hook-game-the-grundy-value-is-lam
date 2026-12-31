/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddLengthRimHookGameTheGrundyValueIsLam.Abacus
public import OddLengthRimHookGameTheGrundyValueIsLam.Bridge

/-!
# Odd-length rim-hook game: the Grundy value is |lam| mod 2 plus twice the parity of the t-weight (`OddLengthRimHookGameTheGrundyValueIsLam`)

Core definitions and pure-kernel theorems for `odd-length-rim-hook-game-the-grundy-value-is-lam`.
Generated and checked by AI systems.

The three theorems of the frozen specification `Challenge.lean` are proved here
with the same names and statements, on top of

* `Bridge.lean`: Young diagrams as bead sets (`beta`); hook lengths are
  bead–gap distances and rim-hook removals are bead moves;
* `Abacus.lean`: a move of length `t` lowers the weight by one, and the
  existence of the parity-preserving and parity-flipping odd moves
  (Lemmas P and F).

Proof outline, for even `t ≥ 2`. Write `f μ = |μ| % 2 + 2 * (w μ % 2)`.
1. Every move changes `f`: an odd move flips `|μ| % 2`; a move of length
   `t` keeps `|μ| % 2` (`t` even) and lowers `w` by exactly one.
2. Every smaller value is reached: `0 < w` gives a move of length `t`;
   `|μ|` odd gives an odd move keeping `w % 2` (Lemma P); `w` odd gives an
   odd move changing `w % 2` (Lemma F).
3. Hence `f` satisfies the mex recursion; any two solutions agree by strong
   induction on `|μ|` (moves lower `|μ|`); P-positions are the zeros.
-/

@[expose] public section

namespace OddLengthRimHookGameTheGrundyValueIsLam

open SimpleGraph

/-! ## Moves lower the size -/

theorem card_add_skew {μ ν : YoungDiagram} (h : ν ≤ μ) :
    ν.card + (μ.cells \ ν.cells).card = μ.card := by
  have hs := YoungDiagram.cells_subset_iff.2 h
  have := Finset.card_sdiff_add_card_eq_card hs
  simp only [YoungDiagram.card]
  omega

theorem card_lt_of_isMove {t : ℕ} {μ ν : YoungDiagram} (h : IsMove t μ ν) :
    ν.card < μ.card :=
  Finset.card_lt_card (YoungDiagram.cells_ssubset_iff.2 h.1.1)

/-! ## The number of beads used for a diagram -/

/-- A number of beads that is a multiple of `t` and at least the number of
rows of `μ`. -/
def beadCount (t : ℕ) (μ : YoungDiagram) : ℕ :=
  t * (μ.colLen 0 + 1)

theorem colLen_le_beadCount {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    μ.colLen 0 ≤ beadCount t μ := by
  unfold beadCount
  nlinarith

/-! ## Parity bookkeeping for the formula -/

theorem grundyFormula_mod_two (t : ℕ) (μ : YoungDiagram) :
    grundyFormula t μ % 2 = μ.card % 2 := by
  unfold grundyFormula
  omega

theorem grundyFormula_div_two (t : ℕ) (μ : YoungDiagram) :
    grundyFormula t μ / 2 = tWeight t μ % 2 := by
  unfold grundyFormula
  omega

/-! ## Every move changes the formula -/

theorem grundyFormula_ne_of_isMove {t : ℕ} (ht : 2 ≤ t) (hte : Even t)
    {μ ν : YoungDiagram} (h : IsMove t μ ν) :
    grundyFormula t ν ≠ grundyFormula t μ := by
  obtain ⟨hr, hl⟩ := h
  have hcard := card_add_skew hr.1.le
  have hNμ : μ.colLen 0 ≤ beadCount t μ := colLen_le_beadCount (by omega) μ
  have hNν : ν.colLen 0 ≤ beadCount t μ :=
    (colLen_zero_le_of_le hr.1.le).trans hNμ
  rcases hl with ⟨hodd, -⟩ | hlt
  · intro heq
    have h2 := congrArg (· % 2) heq
    simp only [grundyFormula_mod_two] at h2
    obtain ⟨k, hk⟩ := hodd
    omega
  · obtain ⟨x, hx, -, hxle, hg, hY⟩ :=
      isBeadMove_of_isRimHookRemoval (beadCount t μ) μ ν hNμ hr
    rw [hlt] at hxle hg hY
    have hw := Bead.wt_move_t t (by omega) _ x hx hxle hg
    rw [← hY, ← tWeight_eq_wt t _ ν hNν, ← tWeight_eq_wt t _ μ hNμ] at hw
    obtain ⟨k, hk⟩ := hte
    intro heq
    have h2 := congrArg (· % 2) heq
    have h3 := congrArg (· / 2) heq
    simp only [grundyFormula_mod_two, grundyFormula_div_two] at h2 h3
    omega

/-! ## Realising bead moves as game moves -/

theorem exists_isMove_of_bead {t : ℕ} (ht : 2 ≤ t) (μ : YoungDiagram) (x h : ℕ)
    (hx : x ∈ beta (beadCount t μ) μ) (hl : IsAllowedLength t h) (hh : h ≤ x)
    (hg : x - h ∉ beta (beadCount t μ) μ) :
    ∃ ν : YoungDiagram, IsMove t μ ν ∧ ν.card + h = μ.card ∧
      tWeight t ν = Bead.wt t (Bead.move (beta (beadCount t μ) μ) x h) := by
  have hNμ := colLen_le_beadCount (by omega : 1 ≤ t) μ
  have h0 : 0 < h := by
    rcases hl with ⟨⟨k, rfl⟩, -⟩ | rfl <;> omega
  obtain ⟨ν, hr, hc, hb⟩ :=
    exists_isRimHookRemoval_of_bead _ μ hNμ x h hx h0 hh hg
  refine ⟨ν, ⟨hr, hc ▸ hl⟩, ?_, ?_⟩
  · rw [← hc]
    exact card_add_skew hr.1.le
  · rw [← hb]
    exact tWeight_eq_wt t _ ν ((colLen_zero_le_of_le hr.1.le).trans hNμ)

/-- For `t ≥ 2`, positive weight gives a move decreasing the size by `t` and the
weight by one. It preserves the parity of the size exactly when `t` is even. -/
theorem exists_isMove_t {t : ℕ} (ht : 2 ≤ t) (μ : YoungDiagram)
    (hw : 0 < tWeight t μ) :
    ∃ ν : YoungDiagram, IsMove t μ ν ∧ ν.card + t = μ.card ∧
      tWeight t ν + 1 = tWeight t μ := by
  have hNμ := colLen_le_beadCount (by omega : 1 ≤ t) μ
  rw [tWeight_eq_wt t (beadCount t μ) μ hNμ] at hw ⊢
  obtain ⟨x, hx, hxt, hg⟩ := Bead.exists_tmove t (by omega) _ hw
  obtain ⟨ν, hm, hc, hwν⟩ :=
    exists_isMove_of_bead ht μ x t hx (Or.inr rfl) hxt hg
  refine ⟨ν, hm, hc, ?_⟩
  rw [hwν]
  exact Bead.wt_move_t t (by omega) _ x hx hxt hg

/-- For even `t ≥ 2`, if `|μ|` is odd, an odd move keeping the parity of the
weight exists. -/
theorem exists_isMove_pres {t : ℕ} (ht : 2 ≤ t) (hte : Even t)
    (μ : YoungDiagram) (hodd : μ.card % 2 = 1) :
    ∃ ν : YoungDiagram, IsMove t μ ν ∧ ν.card % 2 ≠ μ.card % 2 ∧
      tWeight t ν % 2 = tWeight t μ % 2 := by
  have hNμ := colLen_le_beadCount (by omega : 1 ≤ t) μ
  have hcardβ := card_beta _ μ hNμ
  have hsum := card_add_eq_sum_beta _ μ hNμ
  have hdvd : t ∣ (beta (beadCount t μ) μ).card := by
    rw [hcardβ]
    exact Dvd.intro _ rfl
  have hpar : ((beta (beadCount t μ) μ).sum id +
      (beta (beadCount t μ) μ).card * ((beta (beadCount t μ) μ).card - 1) / 2)
        % 2 = 1 := by
    rw [hcardβ, ← hsum]
    generalize beadCount t μ * (beadCount t μ - 1) / 2 = A
    omega
  obtain ⟨x, hx, h, hho, hhle, hhx, hg, hw⟩ :=
    Bead.exists_pres_move t ht hte _ hdvd hpar
  obtain ⟨ν, hm, hc, hwν⟩ :=
    exists_isMove_of_bead ht μ x h hx (Or.inl ⟨hho, hhle⟩) hhx hg
  refine ⟨ν, hm, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := hho
    omega
  · rw [hwν, hw, tWeight_eq_wt t (beadCount t μ) μ hNμ]

/-- For even `t ≥ 2`, if the weight is odd, an odd move changing the parity of
the weight exists. -/
theorem exists_isMove_flip {t : ℕ} (ht : 2 ≤ t) (hte : Even t)
    (μ : YoungDiagram) (hodd : tWeight t μ % 2 = 1) :
    ∃ ν : YoungDiagram, IsMove t μ ν ∧ ν.card % 2 ≠ μ.card % 2 ∧
      tWeight t ν % 2 ≠ tWeight t μ % 2 := by
  have hNμ := colLen_le_beadCount (by omega : 1 ≤ t) μ
  rw [tWeight_eq_wt t (beadCount t μ) μ hNμ] at hodd
  obtain ⟨x, hx, h, hho, hhle, hhx, hg, hw⟩ :=
    Bead.exists_flip_move t ht hte _ hodd
  obtain ⟨ν, hm, hc, hwν⟩ :=
    exists_isMove_of_bead ht μ x h hx (Or.inl ⟨hho, hhle⟩) hhx hg
  refine ⟨ν, hm, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := hho
    omega
  · rw [hwν, tWeight_eq_wt t (beadCount t μ) μ hNμ]
    exact hw

/-! ## The formula satisfies the mex recursion -/

theorem isSpragueGrundyFunction_grundyFormula {t : ℕ} (ht : 2 ≤ t)
    (hte : Even t) : IsSpragueGrundyFunction t (grundyFormula t) := by
  intro μ
  refine ⟨?_, ?_⟩
  · rintro ⟨ν, hm, he⟩
    exact grundyFormula_ne_of_isMove ht hte hm he
  · intro k hk
    have ht2 : t % 2 = 0 := Nat.even_iff.1 hte
    unfold grundyFormula at hk
    -- the three kinds of options
    have hT : 0 < tWeight t μ → ∃ ν, IsMove t μ ν ∧
        grundyFormula t ν = μ.card % 2 + 2 * ((tWeight t μ + 1) % 2) := by
      intro hw
      obtain ⟨ν, hm, hc, hwν⟩ := exists_isMove_t ht μ hw
      refine ⟨ν, hm, ?_⟩
      unfold grundyFormula
      omega
    have hP : μ.card % 2 = 1 → ∃ ν, IsMove t μ ν ∧
        grundyFormula t ν = 0 + 2 * (tWeight t μ % 2) := by
      intro hc
      obtain ⟨ν, hm, hc', hw⟩ := exists_isMove_pres ht hte μ hc
      refine ⟨ν, hm, ?_⟩
      unfold grundyFormula
      omega
    have hF : tWeight t μ % 2 = 1 → ∃ ν, IsMove t μ ν ∧
        grundyFormula t ν = (μ.card + 1) % 2 + 0 := by
      intro hw
      obtain ⟨ν, hm, hc', hw'⟩ := exists_isMove_flip ht hte μ hw
      refine ⟨ν, hm, ?_⟩
      unfold grundyFormula
      omega
    rcases Nat.mod_two_eq_zero_or_one μ.card with hc | hc <;>
      rcases Nat.mod_two_eq_zero_or_one (tWeight t μ) with hw | hw
    · omega
    · have hw0 : 0 < tWeight t μ := by omega
      obtain ⟨ν₀, hm₀, he₀⟩ := hT hw0
      obtain ⟨ν₁, hm₁, he₁⟩ := hF hw
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact ⟨ν₀, hm₀, by omega⟩
      · exact ⟨ν₁, hm₁, by omega⟩
    · obtain ⟨ν₀, hm₀, he₀⟩ := hP hc
      exact ⟨ν₀, hm₀, by omega⟩
    · have hw0 : 0 < tWeight t μ := by omega
      obtain ⟨ν₀, hm₀, he₀⟩ := hF hw
      obtain ⟨ν₁, hm₁, he₁⟩ := hT hw0
      obtain ⟨ν₂, hm₂, he₂⟩ := hP hc
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact ⟨ν₀, hm₀, by omega⟩
      · exact ⟨ν₁, hm₁, by omega⟩
      · exact ⟨ν₂, hm₂, by omega⟩

/-! ## Uniqueness of solutions of the mex recursion -/

theorem IsMex.unique {s : Set ℕ} {m m' : ℕ} (h : IsMex s m) (h' : IsMex s m') :
    m = m' := by
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · exact absurd (h'.2 m hlt) h.1
  · exact heq
  · exact absurd (h.2 m' hgt) h'.1

theorem eq_of_isSpragueGrundyFunction {t : ℕ} {g g' : YoungDiagram → ℕ}
    (hg : IsSpragueGrundyFunction t g) (hg' : IsSpragueGrundyFunction t g') :
    g = g' := by
  have key : ∀ n, ∀ μ : YoungDiagram, μ.card = n → g μ = g' μ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro μ hμ
      have hs : {k | ∃ ν, IsMove t μ ν ∧ g' ν = k} =
          {k | ∃ ν, IsMove t μ ν ∧ g ν = k} := by
        ext k
        constructor
        · rintro ⟨ν, hm, rfl⟩
          exact ⟨ν, hm, ih _ (hμ ▸ card_lt_of_isMove hm) ν rfl⟩
        · rintro ⟨ν, hm, rfl⟩
          exact ⟨ν, hm, (ih _ (hμ ▸ card_lt_of_isMove hm) ν rfl).symm⟩
      have h' := hg' μ
      rw [hs] at h'
      exact (hg μ).unique h'
  funext μ
  exact key _ μ rfl

/-- **Main theorem.** For even `t ≥ 2`, a function `g` satisfies the
Sprague–Grundy recursion of the odd-length rim-hook game if and only if it
is `μ ↦ (|μ| mod 2) + 2 * (w mod 2)`. Hence the Sprague–Grundy value of
every partition is given by that formula. -/
theorem isSpragueGrundyFunction_iff_eq_grundyFormula (t : ℕ) (ht : 2 ≤ t)
    (hte : Even t) (g : YoungDiagram → ℕ) :
    IsSpragueGrundyFunction t g ↔ g = grundyFormula t := by
  constructor
  · intro hg
    exact eq_of_isSpragueGrundyFunction hg
      (isSpragueGrundyFunction_grundyFormula ht hte)
  · rintro rfl
    exact isSpragueGrundyFunction_grundyFormula ht hte

/-! ## P- and N-positions -/

/-- Forward halves of the normal-play equations for the least closed pair: every
move from a P-position leads to an N-position, and some move from an N-position
leads to a P-position. -/
theorem isPPosition_and_isNPosition_unfold (t : ℕ) :
    (∀ μ, IsPPosition t μ → ∀ ν, IsMove t μ ν → IsNPosition t ν) ∧
      (∀ μ, IsNPosition t μ → ∃ ν, IsMove t μ ν ∧ IsPPosition t ν) := by
  -- the pair of "unfolded" predicates is closed
  have hP : ∀ κ : YoungDiagram,
      (∀ ν, IsMove t κ ν →
        (IsNPosition t ν ∧ ∃ ν', IsMove t ν ν' ∧ IsPPosition t ν')) →
      (IsPPosition t κ ∧ ∀ ν, IsMove t κ ν → IsNPosition t ν) := by
    intro κ hκ
    refine ⟨fun P N hP hN => hP κ fun ν hm => (hκ ν hm).1 P N hP hN,
      fun ν hm => (hκ ν hm).1⟩
  have hN : ∀ κ ν : YoungDiagram, IsMove t κ ν →
      (IsPPosition t ν ∧ ∀ ν', IsMove t ν ν' → IsNPosition t ν') →
      (IsNPosition t κ ∧ ∃ ν', IsMove t κ ν' ∧ IsPPosition t ν') := by
    intro κ ν hm hν
    exact ⟨fun P N hP hN => hN κ ν hm (hν.1 P N hP hN), ν, hm, hν.1⟩
  exact ⟨fun μ hμ => (hμ _ _ hP hN).2, fun μ hμ => (hμ _ _ hP hN).2⟩

theorem isPPosition_iff_forall (t : ℕ) (μ : YoungDiagram) :
    IsPPosition t μ ↔ ∀ ν, IsMove t μ ν → IsNPosition t ν :=
  ⟨(isPPosition_and_isNPosition_unfold t).1 μ,
    fun h P N hP _ => hP μ fun ν hm => h ν hm P N hP ‹_›⟩

theorem isNPosition_iff_exists (t : ℕ) (μ : YoungDiagram) :
    IsNPosition t μ ↔ ∃ ν, IsMove t μ ν ∧ IsPPosition t ν :=
  ⟨(isPPosition_and_isNPosition_unfold t).2 μ,
    fun ⟨ν, hm, hν⟩ P N hP hN => hN μ ν hm (hν P N hP hN)⟩

/-- For a Sprague–Grundy function, the P-positions are its zeros and the
N-positions its non-zeros. -/
theorem isPPosition_iff_eq_zero {t : ℕ} {g : YoungDiagram → ℕ}
    (hg : IsSpragueGrundyFunction t g) (μ : YoungDiagram) :
    (IsPPosition t μ ↔ g μ = 0) ∧ (IsNPosition t μ ↔ g μ ≠ 0) := by
  have zero_iff : ∀ κ, g κ = 0 ↔ ∀ ν, IsMove t κ ν → g ν ≠ 0 := by
    intro κ
    constructor
    · intro h0 ν hm hν
      exact (hg κ).1 ⟨ν, hm, hν.trans h0.symm⟩
    · intro h
      by_contra hne
      obtain ⟨ν, hm, hν⟩ := (hg κ).2 0 (Nat.pos_of_ne_zero hne)
      exact h ν hm hν
  have key : ∀ n, ∀ μ : YoungDiagram, μ.card = n →
      (IsPPosition t μ ↔ g μ = 0) ∧ (IsNPosition t μ ↔ g μ ≠ 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro μ hμ
      have hopt : ∀ ν, IsMove t μ ν →
          (IsPPosition t ν ↔ g ν = 0) ∧ (IsNPosition t ν ↔ g ν ≠ 0) :=
        fun ν hm => ih _ (hμ ▸ card_lt_of_isMove hm) ν rfl
      constructor
      · rw [isPPosition_iff_forall, zero_iff]
        exact forall_congr' fun ν => ⟨fun h hm => (hopt ν hm).2.1 (h hm),
          fun h hm => (hopt ν hm).2.2 (h hm)⟩
      · rw [isNPosition_iff_exists, ne_eq, zero_iff]
        push Not
        exact exists_congr fun ν => ⟨fun ⟨hm, h⟩ => ⟨hm, (hopt ν hm).1.1 h⟩,
          fun ⟨hm, h⟩ => ⟨hm, (hopt ν hm).1.2 h⟩⟩
  exact key _ μ rfl

/-- **Corollary (second-player wins).** For even `t ≥ 2`, a partition is a
second-player win exactly when `|μ|` is even and `μ` has an even number of
cells whose hook length is divisible by `t`. -/
theorem isPPosition_iff (t : ℕ) (ht : 2 ≤ t) (hte : Even t)
    (μ : YoungDiagram) :
    IsPPosition t μ ↔ Even μ.card ∧ Even (tWeight t μ) := by
  rw [(isPPosition_iff_eq_zero (isSpragueGrundyFunction_grundyFormula ht hte)
    μ).1, Nat.even_iff, Nat.even_iff]
  unfold grundyFormula
  omega

/-! ## The worked example -/

theorem eq_ofRowLens_of_rowLens_eq {μ : YoungDiagram} {w : List ℕ}
    (hw : w.SortedGE) (h : μ.rowLens = w) : μ = YoungDiagram.ofRowLens w hw := by
  subst h
  exact YoungDiagram.ofRowLens_to_rowLens_eq_self.symm

theorem isMove_two_two_two_one :
    IsMove 2 (YoungDiagram.ofRowLens [2, 2] (by decide))
      (YoungDiagram.ofRowLens [2, 1] (by decide)) := by
  have hsd : (YoungDiagram.ofRowLens [2, 2] (by decide)).cells \
      (YoungDiagram.ofRowLens [2, 1] (by decide)).cells = {(1, 1)} := by
    decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← YoungDiagram.cells_ssubset_iff]
    decide
  · rw [hsd, connected_iff]
    refine ⟨fun u v => ?_, ⟨⟨(1, 1), by simp⟩⟩⟩
    have hu := u.2
    have hv := v.2
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    have huv : u = v := Subtype.ext (hu.trans hv.symm)
    exact huv ▸ Reachable.refl _
  · rw [hsd]
    rintro i j ⟨h1, -, h3, -⟩
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h1 h3
    omega
  · rw [hsd]
    unfold IsAllowedLength
    decide

theorem isMove_two_two_two :
    IsMove 2 (YoungDiagram.ofRowLens [2, 2] (by decide))
      (YoungDiagram.ofRowLens [2] (by decide)) := by
  have hsd : (YoungDiagram.ofRowLens [2, 2] (by decide)).cells \
      (YoungDiagram.ofRowLens [2] (by decide)).cells = {(1, 0), (1, 1)} := by
    decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← YoungDiagram.cells_ssubset_iff]
    decide
  · rw [hsd, connected_iff]
    have hadj : (gridGraph.induce
        (↑({(1, 0), (1, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).Adj
          ⟨(1, 0), by simp⟩ ⟨(1, 1), by simp⟩ := by
      simp [gridGraph, boxProd_adj, hasse_adj, Nat.covBy_iff_add_one_eq]
    refine ⟨fun u v => ?_, ⟨⟨(1, 0), by simp⟩⟩⟩
    obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := v
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Reachable.refl _
    · exact hadj.reachable
    · exact hadj.reachable.symm
    · exact Reachable.refl _
  · rw [hsd]
    rintro i j ⟨h1, -, h3, -⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h3
    omega
  · rw [hsd]
    unfold IsAllowedLength
    decide

/-- **Worked example** (`t = 2`, allowed lengths `{1, 2, 3}`). The diagram
`(2, 2)` has hook lengths `3, 2, 2, 1`, so `|λ| = 4` and `w = 2`; it is a
P-position; `(2, 1)` and `(2)` are options of it, of Grundy value `1` and
`2` respectively (and `(2, 2)` itself has Grundy value `0`). -/
theorem example_two_two (μ ν₁ ν₂ : YoungDiagram) (hμ : μ.rowLens = [2, 2])
    (h₁ : ν₁.rowLens = [2, 1]) (h₂ : ν₂.rowLens = [2]) :
    hookLength μ (0, 0) = 3 ∧ hookLength μ (0, 1) = 2 ∧
      hookLength μ (1, 0) = 2 ∧ hookLength μ (1, 1) = 1 ∧
      μ.card = 4 ∧ tWeight 2 μ = 2 ∧ IsPPosition 2 μ ∧
      IsMove 2 μ ν₁ ∧ IsMove 2 μ ν₂ ∧
      ∀ g : YoungDiagram → ℕ, IsSpragueGrundyFunction 2 g →
        g μ = 0 ∧ g ν₁ = 1 ∧ g ν₂ = 2 := by
  obtain rfl := eq_ofRowLens_of_rowLens_eq (by decide) hμ
  obtain rfl := eq_ofRowLens_of_rowLens_eq (by decide) h₁
  obtain rfl := eq_ofRowLens_of_rowLens_eq (by decide) h₂
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, isMove_two_two_two_one, isMove_two_two_two, ?_⟩
  · rw [isPPosition_iff 2 le_rfl even_two]
    exact ⟨by decide, by decide⟩
  · intro g hg
    rw [isSpragueGrundyFunction_iff_eq_grundyFormula 2 le_rfl even_two] at hg
    subst hg
    exact ⟨by decide, by decide, by decide⟩

/-! ## Selected sanity examples

Concrete equalities about the production definitions, as examples only (not
proofs of a global identity). The hook and weight equalities occur in
Proposition 3 of the paper, and its Box 1 checks the formula value on `(2, 2)`.
The three equalities are listed together in Table 1 of the verification dossier
to Draft 5 of the paper. -/

/-- The corner cell `(0, 0)` of `(2, 2)` has hook length `3`. -/
theorem hookLength_two_two_corner :
    hookLength (YoungDiagram.ofRowLens [2, 2] (by decide)) (0, 0) = 3 := by
  decide

/-- The 2-weight of `(2, 2)` is `2` (its hooks are `3, 2, 2, 1`). -/
theorem tWeight_two_two_two :
    tWeight 2 (YoungDiagram.ofRowLens [2, 2] (by decide)) = 2 := by
  decide

/-- The formula gives `0` on `(2, 2)` at `t = 2`. -/
theorem grundyFormula_two_two_two :
    grundyFormula 2 (YoungDiagram.ofRowLens [2, 2] (by decide)) = 0 := by
  decide

end OddLengthRimHookGameTheGrundyValueIsLam

end
