/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddLengthRimHookGameTheGrundyValueIsLam.Defs
public import OddLengthRimHookGameTheGrundyValueIsLam.Bead

/-!
# From Young diagrams to bead sets

`beta N μ` is the set of beta-numbers `μ_i + (N - 1 - i)`, `i < N`, of a
Young diagram `μ` with at most `N` rows. Cells of `μ` correspond to
(bead, gap) pairs with hook length equal to their distance, and removing a
rim hook (in the sense of `IsRimHookRemoval`: connected skew shape without a
`2 × 2` square) of length `h` is the same as moving a bead down by `h`
into a gap.

Generated and checked by AI systems.
-/

@[expose] public section

namespace OddLengthRimHookGameTheGrundyValueIsLam

/-- The `N` beta-numbers `μ_i + (N - 1 - i)` (`i < N`) of `μ`. -/
def beta (N : ℕ) (μ : YoungDiagram) : Finset ℕ :=
  (Finset.range N).image (fun i => μ.rowLen i + (N - 1 - i))

namespace Bridge

open SimpleGraph

theorem mem_beta {N : ℕ} {μ : YoungDiagram} {z : ℕ} :
    z ∈ beta N μ ↔ ∃ i < N, μ.rowLen i + (N - 1 - i) = z := by
  simp [beta]

theorem rowLen_eq_zero {μ : YoungDiagram} {i : ℕ} (h : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  by_contra hne
  have h1 : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
  have h2 := YoungDiagram.mem_iff_lt_colLen.1 h1
  omega

theorem lt_colLen_of_rowLen_pos {μ : YoungDiagram} {i : ℕ}
    (h : 0 < μ.rowLen i) : i < μ.colLen 0 :=
  YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 h)

theorem rowLen_eq_of {μ : YoungDiagram} {i n : ℕ}
    (h : ∀ j, (i, j) ∈ μ ↔ j < n) : μ.rowLen i = n := by
  rcases lt_trichotomy (μ.rowLen i) n with h1 | h1 | h1
  · have := YoungDiagram.mem_iff_lt_rowLen.1 ((h _).2 h1)
    omega
  · exact h1
  · have := (h _).1 (YoungDiagram.mem_iff_lt_rowLen.2 h1)
    omega

theorem colLen_eq_of {μ : YoungDiagram} {j n : ℕ}
    (h : ∀ i, (i, j) ∈ μ ↔ i < n) : μ.colLen j = n := by
  rcases lt_trichotomy (μ.colLen j) n with h1 | h1 | h1
  · have := YoungDiagram.mem_iff_lt_colLen.1 ((h _).2 h1)
    omega
  · exact h1
  · have := (h _).1 (YoungDiagram.mem_iff_lt_colLen.2 h1)
    omega

theorem rowLen_le_of_le {μ ν : YoungDiagram} (h : ν ≤ μ) (i : ℕ) :
    ν.rowLen i ≤ μ.rowLen i := by
  by_contra hc
  replace hc := lt_of_not_ge hc
  have h1 : (i, μ.rowLen i) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.2 hc
  have h2 := YoungDiagram.mem_iff_lt_rowLen.1 (h h1)
  omega

theorem mem_sdiff_iff {μ ν : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ μ.cells \ ν.cells ↔ j < μ.rowLen i ∧ ν.rowLen i ≤ j := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt]

/-- Beta-numbers strictly decrease along the rows. -/
theorem beta_lt {N : ℕ} (μ : YoungDiagram) {i k : ℕ} (hik : i < k) (hk : k < N) :
    μ.rowLen k + (N - 1 - k) < μ.rowLen i + (N - 1 - i) := by
  have := μ.rowLen_anti i k hik.le
  omega

theorem injOn_beta (N : ℕ) (μ : YoungDiagram) :
    Set.InjOn (fun i => μ.rowLen i + (N - 1 - i)) (Finset.range N : Set ℕ) := by
  intro i hi k hk hik
  simp only [Finset.coe_range, Set.mem_Iio] at hi hk
  simp only at hik
  rcases lt_trichotomy i k with h | h | h
  · have := beta_lt μ h hk
    omega
  · exact h
  · have := beta_lt μ h hi
    omega

theorem card_eq_sum_rowLen (N : ℕ) (μ : YoungDiagram) (hN : μ.colLen 0 ≤ N) :
    μ.card = ∑ i ∈ Finset.range N, μ.rowLen i := by
  have hf : ∀ c ∈ μ.cells, c.1 ∈ Finset.range N := by
    intro c hc
    rw [Finset.mem_range]
    have : c.1 < μ.colLen 0 := by
      rw [← YoungDiagram.mem_iff_lt_colLen]
      exact μ.up_left_mem (le_refl _) (Nat.zero_le _) hc
    omega
  rw [YoungDiagram.card, Finset.card_eq_sum_card_fiberwise hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row]

theorem sum_beta (N : ℕ) (μ : YoungDiagram) (hN : μ.colLen 0 ≤ N) :
    μ.card + N * (N - 1) / 2 = (beta N μ).sum id := by
  rw [beta, Finset.sum_image (injOn_beta N μ), card_eq_sum_rowLen N μ hN]
  simp only [id, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_range_reflect (fun i => i) N, Finset.sum_range_id]


theorem hookLength_eq {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ) :
    hookLength μ (i, j) = (μ.rowLen i - j) + (μ.colLen j - i - 1) := by
  have e1 : μ.cells.filter (fun d => d.1 = (i, j).1 ∧ (i, j).2 ≤ d.2) =
      {i} ×ˢ Finset.Ico j (μ.rowLen i) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, rfl, hb⟩
      exact ⟨rfl, hb, YoungDiagram.mem_iff_lt_rowLen.1 hm⟩
    · rintro ⟨rfl, hb, hb'⟩
      exact ⟨YoungDiagram.mem_iff_lt_rowLen.2 hb', rfl, hb⟩
  have e2 : μ.cells.filter (fun d => d.2 = (i, j).2 ∧ (i, j).1 < d.1) =
      Finset.Ioo i (μ.colLen j) ×ˢ {j} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_Ioo]
    constructor
    · rintro ⟨hm, rfl, ha⟩
      exact ⟨⟨ha, YoungDiagram.mem_iff_lt_colLen.1 hm⟩, rfl⟩
    · rintro ⟨⟨ha, ha'⟩, rfl⟩
      exact ⟨YoungDiagram.mem_iff_lt_colLen.2 ha', rfl, ha⟩
  rw [hookLength, e1, e2, Finset.card_product, Finset.card_product,
    Finset.card_singleton, Finset.card_singleton, Nat.card_Ico, Nat.card_Ioo]
  omega

theorem mem_gapPairs {X : Finset ℕ} {x y : ℕ} :
    (x, y) ∈ Bead.gapPairs X ↔ x ∈ X ∧ y < x ∧ y ∉ X := by
  simp only [Bead.gapPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨hx, -⟩, hy, hg⟩
    exact ⟨hx, hy, hg⟩
  · rintro ⟨hx, hy, hg⟩
    exact ⟨⟨hx, lt_of_lt_of_le hy (Finset.le_sup (f := id) hx)⟩, hy, hg⟩

/-- The last row whose beta-number exceeds a given gap `y`. -/
theorem exists_last (N : ℕ) (μ : YoungDiagram) {y i : ℕ} (hi : i < N)
    (hy : y < μ.rowLen i + (N - 1 - i)) (hg : y ∉ beta N μ) :
    ∃ q, i ≤ q ∧ q < N ∧ y < μ.rowLen q + (N - 1 - q) ∧
      ∀ k, q < k → k < N → μ.rowLen k + (N - 1 - k) < y := by
  have hiN : i ≤ N - 1 := by omega
  refine ⟨Nat.findGreatest (fun k => y < μ.rowLen k + (N - 1 - k)) (N - 1),
    Nat.le_findGreatest hiN hy, ?_,
    Nat.findGreatest_spec (P := fun k => y < μ.rowLen k + (N - 1 - k)) hiN hy,
    fun k hk hkN => ?_⟩
  · have := Nat.findGreatest_le (P := fun k => y < μ.rowLen k + (N - 1 - k)) (N - 1)
    omega
  · have h1 := Nat.findGreatest_is_greatest hk (by omega : k ≤ N - 1)
    have h2 : μ.rowLen k + (N - 1 - k) ≠ y := fun he => hg (mem_beta.2 ⟨k, hkN, he⟩)
    omega

/-- Row-length description of a rim-hook removal from row `p` to row `q`:
the beta-set changes by moving the bead `β_p(μ)` to `β_q(ν)`. -/
theorem beta_struct (N : ℕ) (μ ν : YoungDiagram) (hN : μ.colLen 0 ≤ N) {p q : ℕ}
    (hpq : p ≤ q) (h1 : ∀ i, i < p ∨ q < i → ν.rowLen i = μ.rowLen i)
    (h2 : ∀ i, p ≤ i → i < q → ν.rowLen i + 1 = μ.rowLen (i + 1))
    (h3 : ν.rowLen q < μ.rowLen q) :
    q < N ∧ beta N ν = insert (ν.rowLen q + (N - 1 - q))
        ((beta N μ).erase (μ.rowLen p + (N - 1 - p))) ∧
      ν.rowLen q + (N - 1 - q) ∉ beta N μ := by
  have hqN : q < N := by
    have := lt_colLen_of_rowLen_pos (μ := μ) (i := q) (by omega)
    omega
  refine ⟨hqN, ?_, ?_⟩
  · ext z
    simp only [Finset.mem_insert, Finset.mem_erase, mem_beta]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases lt_or_ge i p with hip | hip
      · have := h1 i (Or.inl hip)
        have := μ.rowLen_anti i p hip.le
        exact Or.inr ⟨by omega, i, hi, by omega⟩
      rcases lt_trichotomy i q with hiq | hiq | hiq
      · have := h2 i hip hiq
        have := μ.rowLen_anti p (i + 1) (by omega)
        exact Or.inr ⟨by omega, i + 1, by omega, by omega⟩
      · subst hiq
        exact Or.inl rfl
      · have := h1 i (Or.inr hiq)
        have := μ.rowLen_anti p i hip
        exact Or.inr ⟨by omega, i, hi, by omega⟩
    · rintro (rfl | ⟨hne, k, hk, rfl⟩)
      · exact ⟨q, hqN, rfl⟩
      rcases lt_trichotomy k p with hkp | hkp | hkp
      · exact ⟨k, hk, by rw [h1 k (Or.inl hkp)]⟩
      · subst hkp
        exact absurd rfl hne
      by_cases hkq : q < k
      · exact ⟨k, hk, by rw [h1 k (Or.inr hkq)]⟩
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have := h2 m (by omega) (by omega)
      exact ⟨m, by omega, by omega⟩
  · rw [mem_beta]
    rintro ⟨k, hk, hke⟩
    by_cases hkq : k ≤ q
    · have := μ.rowLen_anti k q hkq
      omega
    · have := h1 k (Or.inr (by omega))
      have := ν.rowLen_anti q k (by omega)
      omega

/-- The size of the skew shape is the distance the bead moves. -/
theorem card_sdiff_add (N : ℕ) (μ ν : YoungDiagram) (hN : μ.colLen 0 ≤ N) (hle : ν ≤ μ)
    {x y : ℕ} (hx : x ∈ beta N μ) (hy : y ∉ beta N μ)
    (he : beta N ν = insert y ((beta N μ).erase x)) :
    (μ.cells \ ν.cells).card + y = x := by
  have hνN : ν.colLen 0 ≤ N := by
    have : ν.colLen 0 ≤ μ.colLen 0 := by
      by_contra hc
      replace hc := lt_of_not_ge hc
      have h1 : (μ.colLen 0, 0) ∈ ν := YoungDiagram.mem_iff_lt_colLen.2 hc
      have h2 := YoungDiagram.mem_iff_lt_colLen.1 (hle h1)
      omega
    omega
  have e1 := Finset.card_sdiff_add_card_eq_card (YoungDiagram.cells_subset_iff.2 hle)
  have e2 := sum_beta N μ hN
  have e3 := sum_beta N ν hνN
  have e4 := Finset.add_sum_erase (beta N μ) id hx
  have e5 : (beta N ν).sum id = y + ((beta N μ).erase x).sum id := by
    rw [he, Finset.sum_insert (fun hm => hy (Finset.mem_of_mem_erase hm))]
    rfl
  simp only [YoungDiagram.card] at e2 e3
  simp only [id] at e4 e5 e2 e3
  generalize N * (N - 1) / 2 = T at e2 e3
  omega

theorem grid_adj {a b c d : ℕ} :
    gridGraph.Adj (a, b) (c, d) ↔
      (a = c ∧ (b + 1 = d ∨ d + 1 = b)) ∨ (b = d ∧ (a + 1 = c ∨ c + 1 = a)) := by
  simp only [gridGraph, boxProd_adj, hasse_adj, Nat.covBy_iff_add_one_eq]
  tauto

/-- In a connected induced subgraph, a predicate holding at one vertex and
preserved along edges holds everywhere. -/
theorem forall_of_induce_connected {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hc : (G.induce S).Connected) (P : V → Prop) {u : V} (hu : u ∈ S) (hPu : P u)
    (hP : ∀ s ∈ S, P s → ∀ s' ∈ S, G.Adj s s' → P s') {v : V} (hv : v ∈ S) : P v := by
  obtain ⟨w⟩ := hc.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have key : ∀ (a c : S) (_ : (G.induce S).Walk a c), P a → P c := by
    intro a c w
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun ha => ih (hP _ (Subtype.prop _) ha _ (Subtype.prop _) hadj)
  exact key _ _ w hPu

/-- A vertex set is connected if every vertex other than a base point has a
neighbour in the set of smaller potential. -/
theorem induce_connected_of_potential {V : Type*} (G : SimpleGraph V) (S : Set V) {b : V}
    (hb : b ∈ S) (φ : V → ℕ)
    (h : ∀ s ∈ S, s ≠ b → ∃ s' ∈ S, G.Adj s s' ∧ φ s' < φ s) :
    (G.induce S).Connected := by
  have key : ∀ n, ∀ s (hs : s ∈ S), φ s = n →
      (G.induce S).Reachable ⟨b, hb⟩ ⟨s, hs⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hs hn
      by_cases hsb : s = b
      · subst hsb
        rfl
      obtain ⟨s', hs', hadj, hlt⟩ := h s hs hsb
      have r1 := ih (φ s') (hn ▸ hlt) s' hs' rfl
      exact r1.trans (SimpleGraph.Adj.reachable (G := G.induce S) (u := ⟨s', hs'⟩)
        (v := ⟨s, hs⟩) hadj.symm)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨⟨b, hb⟩, fun ⟨s, hs⟩ => key _ s hs rfl⟩

/-- The Young diagram of the cells of `μ` with `j < f i`, for `f` antitone. -/
def ofAnti (μ : YoungDiagram) (f : ℕ → ℕ) (hf : Antitone f) : YoungDiagram where
  cells := μ.cells.filter (fun c => c.2 < f c.1)
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ⊢
    exact ⟨μ.isLowerSet hba ha.1, lt_of_le_of_lt hba.2 (lt_of_lt_of_le ha.2 (hf hba.1))⟩

theorem rowLen_ofAnti (μ : YoungDiagram) (f : ℕ → ℕ) (hf : Antitone f)
    (hle : ∀ i, f i ≤ μ.rowLen i) (i : ℕ) : (ofAnti μ f hf).rowLen i = f i := by
  refine rowLen_eq_of fun j => ?_
  change (i, j) ∈ μ.cells.filter (fun c => c.2 < f c.1) ↔ _
  rw [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  have := hle i
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

theorem ofAnti_le (μ : YoungDiagram) (f : ℕ → ℕ) (hf : Antitone f) : ofAnti μ f hf ≤ μ :=
  YoungDiagram.cells_subset_iff.1 (Finset.filter_subset _ _)

theorem mem_coe_sdiff_iff {μ ν : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ (↑(μ.cells \ ν.cells) : Set (ℕ × ℕ)) ↔
      j < μ.rowLen i ∧ ν.rowLen i ≤ j := by
  rw [Finset.mem_coe, mem_sdiff_iff]

end Bridge

open Bridge

theorem card_beta (N : ℕ) (μ : YoungDiagram) (hN : μ.colLen 0 ≤ N) :
    (beta N μ).card = N := by
  have _ := hN
  rw [beta, Finset.card_image_of_injOn (injOn_beta N μ), Finset.card_range]

theorem card_add_eq_sum_beta (N : ℕ) (μ : YoungDiagram) (hN : μ.colLen 0 ≤ N) :
    μ.card + N * (N - 1) / 2 = (beta N μ).sum id :=
  sum_beta N μ hN

theorem tWeight_eq_wt (t N : ℕ) (μ : YoungDiagram) (hN : μ.colLen 0 ≤ N) :
    tWeight t μ = Bead.wt t (beta N μ) := by
  -- the cell `(i, j)` goes to the pair `(β_i, j + N - μ'_j)`
  have hcol : ∀ j, μ.colLen j ≤ N := fun j => (μ.colLen_anti 0 j (Nat.zero_le _)).trans hN
  have key : ∀ i j, (i, j) ∈ μ →
      i < N ∧ (μ.rowLen i + (N - 1 - i), j + N - μ.colLen j) ∈ Bead.gapPairs (beta N μ) ∧
      hookLength μ (i, j) = μ.rowLen i + (N - 1 - i) - (j + N - μ.colLen j) := by
    intro i j hij
    have hr := YoungDiagram.mem_iff_lt_rowLen.1 hij
    have hc := YoungDiagram.mem_iff_lt_colLen.1 hij
    have hcj := hcol j
    refine ⟨by omega, mem_gapPairs.2 ⟨mem_beta.2 ⟨i, by omega, rfl⟩, by omega, ?_⟩, ?_⟩
    · rw [mem_beta]
      rintro ⟨k, hk, hke⟩
      by_cases hkc : k < μ.colLen j
      · have := YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 hkc)
        omega
      · have : ¬ j < μ.rowLen k := fun h' =>
          hkc (YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 h'))
        omega
    · rw [hookLength_eq hij]
      omega
  rw [tWeight, Bead.wt]
  refine Finset.card_bij (fun c _ => (μ.rowLen c.1 + (N - 1 - c.1), c.2 + N - μ.colLen c.2))
    ?_ ?_ ?_
  · rintro ⟨i, j⟩ hc
    rw [Finset.mem_filter] at hc ⊢
    obtain ⟨-, hm, hh⟩ := key i j hc.1
    exact ⟨hm, hh ▸ hc.2⟩
  · rintro ⟨i, j⟩ hc ⟨i', j'⟩ hc' he
    rw [Finset.mem_filter] at hc hc'
    obtain ⟨hi, -, -⟩ := key i j hc.1
    obtain ⟨hi', -, -⟩ := key i' j' hc'.1
    simp only [Prod.mk.injEq] at he
    have hii : i = i' := injOn_beta N μ (by simpa using hi) (by simpa using hi') he.1
    subst hii
    have hj1 := hcol j
    have hj2 := hcol j'
    rcases lt_trichotomy j j' with h | h | h
    · have := μ.colLen_anti j j' h.le
      omega
    · rw [h]
    · have := μ.colLen_anti j' j h.le
      omega
  · rintro ⟨x, y⟩ hb
    rw [Finset.mem_filter, mem_gapPairs] at hb
    obtain ⟨⟨hx, hyx, hg⟩, hdvd⟩ := hb
    obtain ⟨i, hi, rfl⟩ := mem_beta.1 hx
    obtain ⟨q, hiq, hqN, hyq, hlast⟩ := exists_last N μ hi hyx hg
    -- the column of the cell is `j = y - (N - 1 - q)` and its length is `q + 1`
    have hyN : N - 1 - q ≤ y := by
      by_cases hq : q + 1 < N
      · have := hlast (q + 1) (by omega) hq
        omega
      · omega
    have hcj : μ.colLen (y - (N - 1 - q)) = q + 1 := by
      refine colLen_eq_of fun l => ?_
      rw [YoungDiagram.mem_iff_lt_rowLen]
      constructor
      · intro hl
        by_contra hlq
        have h1 := μ.rowLen_anti (q + 1) l (by omega)
        by_cases hq : q + 1 < N
        · have := hlast (q + 1) (by omega) hq
          omega
        · have := rowLen_eq_zero (μ := μ) (i := q + 1) (by omega)
          omega
      · intro hl
        have := μ.rowLen_anti l q (by omega)
        omega
    have hmem : (i, y - (N - 1 - q)) ∈ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      have := μ.rowLen_anti i q hiq
      omega
    refine ⟨(i, y - (N - 1 - q)), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨hmem, ?_⟩
      obtain ⟨-, -, hh⟩ := key _ _ hmem
      rw [hh]
      simp only at hdvd ⊢
      rw [hcj]
      have : y - (N - 1 - q) + N - (q + 1) = y := by omega
      rw [this]
      exact hdvd
    · simp only [Prod.mk.injEq, hcj, true_and]
      omega

theorem colLen_zero_le_of_le {μ ν : YoungDiagram} (h : ν ≤ μ) :
    ν.colLen 0 ≤ μ.colLen 0 := by
  by_contra hc
  replace hc := lt_of_not_ge hc
  have h1 : (μ.colLen 0, 0) ∈ ν := YoungDiagram.mem_iff_lt_colLen.2 hc
  have h2 := YoungDiagram.mem_iff_lt_colLen.1 (h h1)
  omega

/-- Every rim-hook removal is a bead move of the same length. -/
theorem isBeadMove_of_isRimHookRemoval (N : ℕ) (μ ν : YoungDiagram)
    (hN : μ.colLen 0 ≤ N) (h : IsRimHookRemoval μ ν) :
    Bead.IsBeadMove (beta N μ) (beta N ν) (μ.cells \ ν.cells).card := by
  obtain ⟨hlt, hconn, hno⟩ := h
  have hle : ν ≤ μ := hlt.le
  have hab : ∀ i, ν.rowLen i ≤ μ.rowLen i := rowLen_le_of_le hle
  -- some row of the skew shape is nonempty
  have hex : ∃ i, ν.rowLen i < μ.rowLen i := by
    obtain ⟨c, hcμ, hcν⟩ := Finset.exists_of_ssubset (YoungDiagram.cells_ssubset_iff.2 hlt)
    refine ⟨c.1, ?_⟩
    have h1 := YoungDiagram.mem_iff_lt_rowLen.1 (show (c.1, c.2) ∈ μ from hcμ)
    have h2 : ¬ c.2 < ν.rowLen c.1 := fun h' => hcν (YoungDiagram.mem_iff_lt_rowLen.2 h')
    omega
  -- `p` is the first and `q` the last nonempty row of the skew shape
  obtain ⟨p, hp, hbelow⟩ : ∃ p, ν.rowLen p < μ.rowLen p ∧
      ∀ i < p, ν.rowLen i = μ.rowLen i :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => by
      have := Nat.find_min hex hi
      have := hab i
      omega⟩
  have hpN : p ≤ N := by
    have := lt_colLen_of_rowLen_pos (μ := μ) (i := p) (by omega)
    omega
  obtain ⟨q, hpq, hq, habove⟩ : ∃ q, p ≤ q ∧ ν.rowLen q < μ.rowLen q ∧
      ∀ i, q < i → ν.rowLen i = μ.rowLen i := by
    refine ⟨Nat.findGreatest (fun i => ν.rowLen i < μ.rowLen i) N,
      Nat.le_findGreatest hpN hp,
      Nat.findGreatest_spec (P := fun i => ν.rowLen i < μ.rowLen i) hpN hp, fun i hi => ?_⟩
    by_cases hiN : i ≤ N
    · have := Nat.findGreatest_is_greatest hi hiN
      have := hab i
      omega
    · have := rowLen_eq_zero (μ := μ) (i := i) (by omega)
      have := hab i
      omega
  -- consecutive nonempty rows overlap in exactly one column
  have hlink : ∀ k, p ≤ k → k < q → ν.rowLen k + 1 = μ.rowLen (k + 1) := by
    intro k hpk hkq
    have h1 : ν.rowLen k < μ.rowLen (k + 1) := by
      by_contra hc
      replace hc := le_of_not_gt hc
      have := forall_of_induce_connected hconn (fun s => s.1 ≤ k) (u := (p, ν.rowLen p))
        (mem_coe_sdiff_iff.2 ⟨hp, le_rfl⟩) hpk ?_ (v := (q, ν.rowLen q))
        (mem_coe_sdiff_iff.2 ⟨hq, le_rfl⟩)
      · simp only at this
        omega
      rintro ⟨i, j⟩ hs hi ⟨i', j'⟩ hs' hadj
      rw [mem_coe_sdiff_iff] at hs hs'
      rw [grid_adj] at hadj
      simp only at hi ⊢
      rcases hadj with ⟨rfl, -⟩ | ⟨rfl, h | h⟩
      · exact hi
      · by_contra hk
        obtain rfl : i = k := by omega
        subst h
        omega
      · omega
    by_contra hc
    have a1 := μ.rowLen_anti k (k + 1) (by omega)
    have a2 := ν.rowLen_anti k (k + 1) (by omega)
    apply hno k (μ.rowLen (k + 1) - 2)
    simp only [mem_sdiff_iff]
    omega
  obtain ⟨hqN, hbeta, hy⟩ := beta_struct N μ ν hN hpq
    (fun i hi => hi.elim (hbelow i) (habove i)) hlink hq
  have hx : μ.rowLen p + (N - 1 - p) ∈ beta N μ := mem_beta.2 ⟨p, by omega, rfl⟩
  have hcard := card_sdiff_add N μ ν hN hle hx hy hbeta
  have hlt' : ν.rowLen q + (N - 1 - q) < μ.rowLen p + (N - 1 - p) := by
    have := μ.rowLen_anti p q hpq
    omega
  have hsub : μ.rowLen p + (N - 1 - p) - (μ.cells \ ν.cells).card =
      ν.rowLen q + (N - 1 - q) := by omega
  refine ⟨_, hx, by omega, by omega, hsub ▸ hy, ?_⟩
  rw [Bead.move, hbeta, hsub]

/-- Every bead move is realised by a rim-hook removal of the same length. -/
theorem exists_isRimHookRemoval_of_bead (N : ℕ) (μ : YoungDiagram)
    (hN : μ.colLen 0 ≤ N) (x h : ℕ) (hx : x ∈ beta N μ) (h0 : 0 < h)
    (hh : h ≤ x) (hg : x - h ∉ beta N μ) :
    ∃ ν : YoungDiagram, IsRimHookRemoval μ ν ∧ (μ.cells \ ν.cells).card = h ∧
      beta N ν = Bead.move (beta N μ) x h := by
  obtain ⟨p, hpN, hpx⟩ := mem_beta.1 hx
  have hyx : x - h < μ.rowLen p + (N - 1 - p) := by omega
  obtain ⟨q, hpq, hqN, hyq, hlast⟩ := exists_last N μ hpN hyx hg
  have hyN : N - 1 - q ≤ x - h := by
    by_cases hq : q + 1 < N
    · have := hlast (q + 1) (by omega) hq
      omega
    · omega
  have hq1 : μ.rowLen (q + 1) ≤ x - h - (N - 1 - q) := by
    by_cases hq : q + 1 < N
    · have := hlast (q + 1) (by omega) hq
      omega
    · have := rowLen_eq_zero (μ := μ) (i := q + 1) (by omega)
      omega
  -- the new row lengths
  let f : ℕ → ℕ := fun i =>
    if i < p then μ.rowLen i
    else if i < q then μ.rowLen (i + 1) - 1
    else if i = q then x - h - (N - 1 - q)
    else μ.rowLen i
  have hf : Antitone f := by
    refine antitone_nat_of_succ_le fun n => ?_
    have a1 := μ.rowLen_anti n (n + 1) (by omega)
    have a2 := μ.rowLen_anti (n + 1) (n + 1 + 1) (by omega)
    simp only [f]
    split_ifs <;> first | omega | (subst_vars; omega)
  have hfle : ∀ i, f i ≤ μ.rowLen i := by
    intro i
    have a1 := μ.rowLen_anti i (i + 1) (by omega)
    simp only [f]
    split_ifs <;> first | omega | (subst_vars; omega)
  obtain ⟨ν, hνle, hν⟩ : ∃ ν : YoungDiagram, ν ≤ μ ∧ ∀ i, ν.rowLen i = f i :=
    ⟨ofAnti μ f hf, ofAnti_le μ f hf, rowLen_ofAnti μ f hf hfle⟩
  have H1 : ∀ i, i < p ∨ q < i → ν.rowLen i = μ.rowLen i := by
    intro i hi
    rw [hν]
    simp only [f]
    split_ifs <;> omega
  have H2 : ∀ i, p ≤ i → i < q → ν.rowLen i + 1 = μ.rowLen (i + 1) := by
    intro i hpi hiq
    have := μ.rowLen_anti (i + 1) q (by omega)
    rw [hν]
    simp only [f, show ¬ i < p by omega, hiq, ↓reduceIte]
    omega
  have hfq : ν.rowLen q = x - h - (N - 1 - q) := by
    rw [hν]
    simp only [f, show ¬ q < p by omega, lt_irrefl, ↓reduceIte]
  have H3 : ν.rowLen q < μ.rowLen q := by
    rw [hfq]
    omega
  obtain ⟨-, hbeta, hyn⟩ := beta_struct N μ ν hN hpq H1 H2 H3
  have hνq : ν.rowLen q + (N - 1 - q) = x - h := by
    rw [hfq]
    omega
  rw [hνq, hpx] at hbeta
  rw [hνq] at hyn
  have hcard := card_sdiff_add N μ ν hN hνle hx hyn hbeta
  refine ⟨ν, ⟨lt_of_le_of_ne hνle fun he => ?_, ?_, ?_⟩, by omega,
    by rw [hbeta, Bead.move]⟩
  · rw [he] at H3
    exact lt_irrefl _ H3
  · -- connected: every cell steps left, or down at the left end of its row,
    -- towards the base cell `(q, ν_q)`
    refine induce_connected_of_potential gridGraph _ (b := (q, ν.rowLen q))
      (mem_coe_sdiff_iff.2 ⟨H3, le_rfl⟩) (fun s => (q - s.1) + s.2) ?_
    rintro ⟨i, j⟩ hs hne
    rw [mem_coe_sdiff_iff] at hs
    by_cases hj : ν.rowLen i < j
    · exact ⟨(i, j - 1), mem_coe_sdiff_iff.2 ⟨by omega, by omega⟩,
        grid_adj.2 (Or.inl ⟨rfl, Or.inr (by omega)⟩), by simp only; omega⟩
    have hj' : ν.rowLen i = j := by omega
    have hpi : p ≤ i := by
      by_contra hc
      have := H1 i (Or.inl (by omega))
      omega
    have hiq : i < q := by
      rcases lt_trichotomy i q with h' | h' | h'
      · exact h'
      · subst h'
        exact absurd (by rw [hj']) hne
      · have := H1 i (Or.inr h')
        omega
    have := H2 i hpi hiq
    have := ν.rowLen_anti i (i + 1) (by omega)
    exact ⟨(i + 1, j), mem_coe_sdiff_iff.2 ⟨by omega, by omega⟩,
      grid_adj.2 (Or.inr ⟨rfl, Or.inl rfl⟩), by simp only; omega⟩
  · -- no `2 × 2` square: consecutive rows share exactly one column
    rintro i j ⟨h1, -, -, h4⟩
    rw [mem_sdiff_iff] at h1 h4
    have hpi : p ≤ i := by
      by_contra hc
      have := H1 i (Or.inl (by omega))
      omega
    have hiq : i < q := by
      by_contra hc
      have := H1 (i + 1) (Or.inr (by omega))
      omega
    have := H2 i hpi hiq
    omega

end OddLengthRimHookGameTheGrundyValueIsLam

end
