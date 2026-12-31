/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddLengthRimHookGameTheGrundyValueIsLam.Bead

/-!
# Combinatorics of bead sets on a `t`-abacus

Pure `Finset ℕ` results about the weight `Bead.wt t X` (number of
(bead, gap) pairs at distance divisible by `t`) under bead moves, and the
three existence lemmas that drive the Sprague–Grundy computation:

* `wt_move_t`: a move of length `t` lowers `wt` by exactly one;
* `exists_tmove`: if `wt t X > 0` some move of length `t` exists;
* `exists_pres_move` (Lemma P): for even `t ≥ 2`, if `t ∣ |X|` and the size of
  the partition encoded by `X` is odd, some odd move of length at most `t + 1`
  keeps the parity of `wt` (the proof uses the lengths `1` and `t + 1`);
* `exists_flip_move` (Lemma F): for even `t ≥ 2`, if `wt` is odd, some odd move
  of length at most `t + 1` changes the parity of `wt`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace OddLengthRimHookGameTheGrundyValueIsLam.Bead

open Finset

lemma mem_gapPairs {X : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ gapPairs X ↔ p.1 ∈ X ∧ p.2 < p.1 ∧ p.2 ∉ X := by
  unfold gapPairs
  simp only [mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, lt_of_lt_of_le h2 (Finset.le_sup (f := id) h1)⟩, h2, h3⟩

/-- For `y ≤ x`, `t ∣ x - y` iff `x` and `y` lie on the same runner. -/
lemma dvd_sub_iff {t x y : ℕ} (h : y ≤ x) : t ∣ x - y ↔ y % t = x % t :=
  (Nat.modEq_iff_dvd' h).symm

/-- Ordered pairs `(u, v)` of beads of `A` on a common runner with `v < u`. -/
def samePairs (t : ℕ) (A : Finset ℕ) : ℕ :=
  ∑ u ∈ A, #{v ∈ A | v < u ∧ v % t = u % t}

/-- Exactly `x / t` positions below `x` lie on the runner of `x`. -/
lemma card_below (t x : ℕ) (ht : 0 < t) :
    #{y ∈ range x | y % t = x % t} = x / t := by
  have e : {y ∈ range x | y % t = x % t} = {y ∈ range x | y ≡ x [MOD t]} :=
    filter_congr (fun y _ => Iff.rfl)
  rw [e, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card x ht x]
  simp

/-- `wt` as a sum over beads of the gaps below them on their runner. -/
lemma wt_eq_sum (t : ℕ) (X : Finset ℕ) :
    wt t X = ∑ x ∈ X, #{y ∈ range x | y ∉ X ∧ y % t = x % t} := by
  unfold wt
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := X)]
  · refine sum_congr rfl (fun x hx => ?_)
    refine card_nbij' (fun p => p.2) (fun y => (x, y)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_coe, mem_filter, mem_gapPairs] at hp
      obtain ⟨⟨⟨_, h2, h3⟩, h4⟩, h5⟩ := hp
      subst h5
      simp only [mem_coe, mem_filter, mem_range]
      exact ⟨h2, h3, (dvd_sub_iff h2.le).1 h4⟩
    · intro y hy
      simp only [mem_coe, mem_filter, mem_range] at hy
      obtain ⟨h1, h2, h3⟩ := hy
      simp only [mem_coe, mem_filter, mem_gapPairs]
      exact ⟨⟨⟨hx, h1, h2⟩, (dvd_sub_iff h1.le).2 h3⟩, by simp⟩
    · intro p hp
      simp only [mem_coe, mem_filter] at hp
      obtain ⟨_, h5⟩ := hp
      ext <;> simp [h5]
    · intro y _; rfl
  · intro p hp
    simp only [mem_coe, mem_filter, mem_gapPairs] at hp
    exact hp.1.1

/-- Closed formula: `wt t X + samePairs t X = ∑_{x ∈ X} x / t`. -/
lemma wt_add_samePairs (t : ℕ) (ht : 0 < t) (X : Finset ℕ) :
    wt t X + samePairs t X = ∑ x ∈ X, x / t := by
  rw [wt_eq_sum, samePairs, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  rw [← card_below t x ht,
    ← card_filter_add_card_filter_not (s := {y ∈ range x | y % t = x % t})
      (fun y => y ∉ X)]
  congr 1
  · congr 1; ext y; simp only [mem_filter, mem_range]; tauto
  · congr 1; ext y; simp only [mem_filter, mem_range, not_not]; tauto

lemma samePairs_insert (t : ℕ) (A : Finset ℕ) (z : ℕ) (hz : z ∉ A) :
    samePairs t (insert z A) = samePairs t A + #{v ∈ A | v % t = z % t} := by
  unfold samePairs
  rw [sum_insert hz, filter_insert]
  simp only [lt_irrefl, false_and, ↓reduceIte]
  have h1 : ∀ u ∈ A, #{v ∈ insert z A | v < u ∧ v % t = u % t} =
      #{v ∈ A | v < u ∧ v % t = u % t} + if z < u ∧ z % t = u % t then 1 else 0 := by
    intro u _
    rw [filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp [hz])]
    · rfl
  rw [sum_congr rfl h1, sum_add_distrib, ← card_filter]
  have h2 : #{v ∈ A | v % t = z % t} =
      #{v ∈ A | v < z ∧ v % t = z % t} + #{u ∈ A | z < u ∧ z % t = u % t} := by
    rw [← card_filter_add_card_filter_not (s := {v ∈ A | v % t = z % t}) (fun v => v < z)]
    congr 1
    · congr 1; ext v; simp only [mem_filter]; tauto
    · congr 1; ext v; simp only [mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, ?_, h2.symm⟩
        rcases lt_trichotomy v z with h | h | h
        · exact absurd h h3
        · exact absurd (h ▸ h1) hz
        · exact h
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3.symm⟩, by omega⟩
  omega

/-- The sum of levels and `samePairs` under a move, through `X.erase x`. -/
lemma wt_move_aux (t : ℕ) (ht : 0 < t) (X : Finset ℕ) (x z : ℕ) (hx : x ∈ X)
    (hz : z ∉ X) :
    wt t (insert z (X.erase x)) + samePairs t (X.erase x) +
        #{v ∈ X.erase x | v % t = z % t} =
      ∑ y ∈ X.erase x, y / t + z / t ∧
    wt t X + samePairs t (X.erase x) + #{v ∈ X.erase x | v % t = x % t} =
      ∑ y ∈ X.erase x, y / t + x / t := by
  have hz' : z ∉ X.erase x := fun h => hz (mem_of_mem_erase h)
  constructor
  · have := wt_add_samePairs t ht (insert z (X.erase x))
    rw [samePairs_insert t _ z hz', sum_insert hz'] at this
    omega
  · have := wt_add_samePairs t ht X
    rw [← insert_erase hx, samePairs_insert t _ x (notMem_erase x X),
      sum_insert (notMem_erase x X), insert_erase hx] at this
    omega

/-- A move of length `t` lowers `wt t` by exactly one. -/
theorem wt_move_t (t : ℕ) (ht : 0 < t) (X : Finset ℕ) (x : ℕ) (hx : x ∈ X)
    (hxt : t ≤ x) (hg : x - t ∉ X) :
    wt t (move X x t) + 1 = wt t X := by
  obtain ⟨h1, h2⟩ := wt_move_aux t ht X x (x - t) hx hg
  have hmod : (x - t) % t = x % t := by
    conv_rhs => rw [← Nat.sub_add_cancel hxt]
    simp
  have hdiv : (x - t) / t + 1 = x / t := by
    conv_rhs => rw [← Nat.sub_add_cancel hxt]
    rw [Nat.add_div_right _ ht]
  rw [hmod] at h1
  unfold move
  omega

/-- If some pair is at distance divisible by `t`, a move of length `t`
exists. -/
theorem exists_tmove (t : ℕ) (ht : 0 < t) (X : Finset ℕ) (hw : 0 < wt t X) :
    ∃ x ∈ X, t ≤ x ∧ x - t ∉ X := by
  -- `wt` is positive, so `t ∣ x - y` for some pair; `0 < t` is not needed.
  have _ := ht
  obtain ⟨p, hp⟩ := card_pos.1 hw
  simp only [mem_filter, mem_gapPairs] at hp
  obtain ⟨⟨hx, hlt, hy⟩, hd⟩ := hp
  obtain ⟨m, hm⟩ := hd
  have key : ∀ m : ℕ, ∀ x ∈ X, m * t ≤ x → x - m * t ∉ X →
      ∃ x ∈ X, t ≤ x ∧ x - t ∉ X := by
    intro m
    induction m with
    | zero => intro x hx _ h; simp at h; exact absurd hx h
    | succ m ih =>
      intro x hx hle hnot
      by_cases h : x - t ∈ X
      · refine ih (x - t) h ?_ ?_
        · rw [Nat.succ_mul] at hle; omega
        · rw [Nat.succ_mul] at hle hnot
          rwa [Nat.sub_sub, Nat.add_comm]
      · refine ⟨x, hx, ?_, h⟩
        rw [Nat.succ_mul] at hle; omega
  refine key m p.1 hx ?_ ?_
  · rw [Nat.mul_comm, ← hm]; omega
  · rw [Nat.mul_comm, ← hm, Nat.sub_sub_self hlt.le]; exact hy


/-! ### Odd moves: the parity formula -/

/-- `wt` under a move between two different runners. -/
lemma wt_move_cross (t : ℕ) (ht : 0 < t) (X : Finset ℕ) (x h : ℕ) (hx : x ∈ X)
    (hg : x - h ∉ X) (hr : (x - h) % t ≠ x % t) :
    wt t (move X x h) + x / t + runnerCount t X ((x - h) % t) + 1 =
      wt t X + (x - h) / t + runnerCount t X (x % t) := by
  obtain ⟨h1, h2⟩ := wt_move_aux t ht X x (x - h) hx hg
  have e1 : #{v ∈ X.erase x | v % t = (x - h) % t} =
      runnerCount t X ((x - h) % t) := by
    unfold runnerCount
    rw [filter_erase, erase_eq_of_notMem]
    simp only [mem_filter, not_and]
    exact fun _ h' => hr h'.symm
  have e2 : #{v ∈ X.erase x | v % t = x % t} + 1 = runnerCount t X (x % t) := by
    unfold runnerCount
    rw [filter_erase, card_erase_of_mem (by simp [hx])]
    have : 0 < #{v ∈ X | v % t = x % t} := card_pos.2 ⟨x, by simp [hx]⟩
    omega
  unfold move
  omega

/-! ### Extended runners

Integer positions `p < 0` count as beads. The extended runner `i : ℤ` has its
cell at level `a : ℤ` at position `a * t + i`; its charge `chg t X i` is the
number of beads on runner `i % t` minus `i / t`. -/

/-- Extended bead predicate: negative positions are beads. -/
def bd (X : Finset ℕ) (p : ℤ) : Prop := p < 0 ∨ (0 ≤ p ∧ p.toNat ∈ X)

instance (X : Finset ℕ) : DecidablePred (bd X) := fun _ => instDecidableOr

/-- Charge of the extended runner `i`. -/
def chg (t : ℕ) (X : Finset ℕ) (i : ℤ) : ℤ :=
  (runnerCount t X (i % (t : ℤ)).toNat : ℤ) - i / t

/-- Beads of the extended runner `i` at levels in `[-M, M)`. -/
def cnt (t : ℕ) (X : Finset ℕ) (M : ℕ) (i : ℤ) : ℕ :=
  #{a ∈ Ico (-(M : ℤ)) M | bd X (a * t + i)}

lemma lt_zero_iff_level {t : ℕ} (ht : 0 < t) (a i : ℤ) :
    a * t + i < 0 ↔ a < -(i / t) := by
  have h1 := Int.ediv_mul_add_emod i t
  have h2 := Int.emod_nonneg i (by omega : (t : ℤ) ≠ 0)
  have h3 := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < t)
  have e : a * t + i = (a + i / t) * t + i % t := by rw [add_mul]; linarith
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  rw [e]
  constructor
  · intro h
    by_contra hc
    have : 0 ≤ (a + i / t) * t := mul_nonneg (by omega) ht'.le
    omega
  · intro h
    have : (a + i / t + 1) * t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) ht'.le
    rw [add_mul] at this
    omega

lemma natAbs_le_of_mul {q p : ℤ} {t : ℕ} (ht : 0 < t) (h : q * t = p) :
    q.natAbs ≤ p.natAbs := by
  rw [← h, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_right _ ht

/-- `(n : ℕ) % t` in terms of the integer residue. -/
lemma natMod_eq_toNat {t : ℕ} (n : ℕ) (i : ℤ) (h : (n : ℤ) % t = i % t) :
    n % t = (i % (t : ℤ)).toNat := by
  have : ((n % t : ℕ) : ℤ) = i % t := by rw [Int.natCast_mod]; exact h
  omega

/-- Window counts of an extended runner: `cnt = M + chg` for large `M`. -/
lemma cnt_eq {t : ℕ} (ht : 0 < t) (X : Finset ℕ) (i : ℤ) (M : ℕ)
    (hM : X.sup id + i.natAbs + 1 ≤ M) :
    (cnt t X M i : ℤ) = M + chg t X i := by
  have hk := Int.natAbs_ediv_le_natAbs i t
  have hr0 := Int.emod_nonneg i (by omega : (t : ℤ) ≠ 0)
  unfold cnt chg
  rw [← card_filter_add_card_filter_not
    (s := {a ∈ Ico (-(M : ℤ)) M | bd X (a * t + i)}) (fun a => a * t + i < 0)]
  have e1 : {a ∈ {a ∈ Ico (-(M : ℤ)) M | bd X (a * t + i)} | a * t + i < 0} =
      Ico (-(M : ℤ)) (-(i / t)) := by
    ext a
    simp only [mem_filter, mem_Ico, lt_zero_iff_level ht]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨h1, by omega⟩, Or.inl ((lt_zero_iff_level ht a i).2 h2)⟩, h2⟩
  have e2 : #{a ∈ {a ∈ Ico (-(M : ℤ)) M | bd X (a * t + i)} | ¬ a * t + i < 0} =
      runnerCount t X (i % (t : ℤ)).toNat := by
    unfold runnerCount
    refine card_nbij' (fun a => (a * t + i).toNat) (fun y => ((y : ℤ) - i) / t)
      ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_coe, mem_filter, mem_Ico] at ha ⊢
      obtain ⟨⟨_, h1⟩, h2⟩ := ha
      have hnn : 0 ≤ a * t + i := by omega
      have hX : (a * t + i).toNat ∈ X := by
        rcases h1 with h1 | h1
        · omega
        · exact h1.2
      refine ⟨hX, ?_⟩
      apply natMod_eq_toNat
      rw [Int.toNat_of_nonneg hnn, Int.add_comm, Int.add_mul_emod_self_right]
    · intro y hy
      simp only [mem_coe, mem_filter, mem_Ico] at hy ⊢
      obtain ⟨hyX, hym⟩ := hy
      have hm : (y : ℤ) % t = i % t := by
        rw [← Int.natCast_mod, hym, Int.toNat_of_nonneg hr0]
      have hdvd : (t : ℤ) ∣ (y : ℤ) - i := Int.ModEq.dvd hm.symm
      have hq : ((y : ℤ) - i) / t * t = y - i := Int.ediv_mul_cancel hdvd
      have hyM : y ≤ X.sup id := Finset.le_sup (f := id) hyX
      have hb := natAbs_le_of_mul ht hq
      have e : ((y : ℤ) - i) / t * t + i = y := by rw [hq, sub_add_cancel]
      refine ⟨⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, ?_⟩⟩, by omega⟩
      rw [e, Int.toNat_natCast]
      exact hyX
    · intro a ha
      simp only [mem_coe, mem_filter] at ha
      have hnn : 0 ≤ a * t + i := by
        rcases ha.1.2 with h | h
        · exact absurd h ha.2
        · exact h.1
      simp only
      rw [Int.toNat_of_nonneg hnn, add_sub_cancel_right,
        Int.mul_ediv_cancel _ (by omega : (t : ℤ) ≠ 0)]
    · intro y hy
      simp only [mem_coe, mem_filter] at hy
      obtain ⟨_, hym⟩ := hy
      have hm : (y : ℤ) % t = i % t := by
        rw [← Int.natCast_mod, hym, Int.toNat_of_nonneg hr0]
      have hq : ((y : ℤ) - i) / t * t = y - i :=
        Int.ediv_mul_cancel (Int.ModEq.dvd hm.symm)
      simp only
      rw [hq, sub_add_cancel, Int.toNat_natCast]
  rw [e1, e2, Int.card_Ico]
  omega

/-- Inclusion of extended runners bounds the charges. -/
lemma chg_le_of_imp {t : ℕ} (ht : 0 < t) (X : Finset ℕ) {i j : ℤ}
    (h : ∀ a, bd X (a * t + i) → bd X (a * t + j)) : chg t X i ≤ chg t X j := by
  have hi := cnt_eq ht X i (X.sup id + i.natAbs + j.natAbs + 1) (by omega)
  have hj := cnt_eq ht X j (X.sup id + i.natAbs + j.natAbs + 1) (by omega)
  have : cnt t X (X.sup id + i.natAbs + j.natAbs + 1) i ≤
      cnt t X (X.sup id + i.natAbs + j.natAbs + 1) j :=
    card_le_card (monotone_filter_right _ (fun a _ => h a))
  omega

/-- Inclusion of extended runners with equal charge is equality. -/
lemma bd_iff_of_imp {t : ℕ} (ht : 0 < t) (X : Finset ℕ) {i j : ℤ}
    (h : ∀ a, bd X (a * t + i) → bd X (a * t + j)) (hc : chg t X i = chg t X j)
    (a : ℤ) : bd X (a * t + i) ↔ bd X (a * t + j) := by
  set M := X.sup id + i.natAbs + j.natAbs + a.natAbs + 1
  have hi := cnt_eq ht X i M (by omega)
  have hj := cnt_eq ht X j M (by omega)
  have hsub : {b ∈ Ico (-(M : ℤ)) M | bd X (b * t + i)} ⊆
      {b ∈ Ico (-(M : ℤ)) M | bd X (b * t + j)} :=
    monotone_filter_right _ (fun b _ => h b)
  have heq := eq_of_subset_of_card_le hsub (by unfold cnt at hi hj; omega)
  have ha : a ∈ Ico (-(M : ℤ)) M := by simp only [mem_Ico]; omega
  refine ⟨h a, fun hb => ?_⟩
  have : a ∈ {b ∈ Ico (-(M : ℤ)) M | bd X (b * t + j)} := mem_filter.2 ⟨ha, hb⟩
  rw [← heq] at this
  exact (mem_filter.1 this).2

/-- `x / t + B_{x % t}` versus the charge of an extended runner through `x`. -/
lemma phi_link {t : ℕ} (ht : 0 < t) (X : Finset ℕ) (x : ℕ) (a i : ℤ)
    (hx : (x : ℤ) = a * t + i) :
    ((x / t : ℕ) : ℤ) + runnerCount t X (x % t) = a + chg t X i + 2 * (i / t) := by
  have hm : x % t = (i % (t : ℤ)).toNat := by
    apply natMod_eq_toNat
    rw [hx, Int.add_comm, Int.add_mul_emod_self_right]
  have hd : ((x / t : ℕ) : ℤ) = i / t + a := by
    rw [Int.natCast_div, hx, Int.add_comm, Int.add_mul_ediv_right _ _ (by omega)]
  rw [hm, hd, chg]
  ring

/-- A bead of the extended runner `i` either sits above a bead at distance
`h`, or yields a real move whose parity effect is given by the charges. -/
lemma bd_or_move {t : ℕ} (ht : 0 < t) (X : Finset ℕ) (h : ℕ) (hnd : ¬ t ∣ h)
    (i a : ℤ) (hb : bd X (a * t + i)) :
    bd X (a * t + (i - h)) ∨ ∃ x ∈ X, h ≤ x ∧ x - h ∉ X ∧
      (2 : ℤ) ∣ (wt t (move X x h) : ℤ) + wt t X + 1 + chg t X i +
        chg t X (i - h) := by
  rcases hb with hb | ⟨hb0, hbX⟩
  · left; left; omega
  · have hxz : (((a * t + i).toNat : ℕ) : ℤ) = a * t + i := Int.toNat_of_nonneg hb0
    by_cases hhx : h ≤ (a * t + i).toNat
    · by_cases hz : (a * t + i).toNat - h ∈ X
      · left; right
        refine ⟨by omega, ?_⟩
        have : (a * t + (i - h)).toNat = (a * t + i).toNat - h := by omega
        rw [this]; exact hz
      · right
        refine ⟨(a * t + i).toNat, hbX, hhx, hz, ?_⟩
        have hr : ((a * t + i).toNat - h) % t ≠ (a * t + i).toNat % t := by
          intro e
          apply hnd
          have := (dvd_sub_iff (Nat.sub_le (a * t + i).toNat h)).2 e
          rwa [Nat.sub_sub_self hhx] at this
        have e1 := wt_move_cross t ht X _ h hbX hz hr
        have e2 := phi_link ht X _ a i hxz
        have e3 := phi_link ht X ((a * t + i).toNat - h) a (i - h)
          (by rw [Nat.cast_sub hhx, hxz]; ring)
        omega
    · left; left; omega

/-! ### Charges along the extended runners -/

lemma chg_add_mul {t : ℕ} (ht : 0 < t) (X : Finset ℕ) (i k : ℤ) :
    chg t X (i + k * t) = chg t X i - k := by
  unfold chg
  rw [Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ (by omega)]
  ring

lemma chg_natCast {t : ℕ} (X : Finset ℕ) (r : ℕ) (hr : r < t) :
    chg t X r = runnerCount t X r := by
  unfold chg
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  simp

lemma card_eq_sum_runner {t : ℕ} (ht : 0 < t) (X : Finset ℕ) :
    X.card = ∑ r ∈ range t, runnerCount t X r := by
  unfold runnerCount
  exact card_eq_sum_card_fiberwise (fun x _ => by simp [Nat.mod_lt _ ht])

lemma sum_id_eq (t : ℕ) (X : Finset ℕ) :
    X.sum id = t * ∑ x ∈ X, x / t + ∑ x ∈ X, x % t := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun x _ => (Nat.div_add_mod x t).symm)

lemma sum_mod_eq {t : ℕ} (ht : 0 < t) (X : Finset ℕ) :
    ∑ x ∈ X, x % t = ∑ r ∈ range t, r * runnerCount t X r := by
  rw [← sum_fiberwise_of_maps_to (g := (· % t)) (t := range t)
    (fun x _ => mem_range.2 (Nat.mod_lt _ ht))]
  refine sum_congr rfl (fun r _ => ?_)
  rw [sum_congr rfl (fun x hx => (mem_filter.1 hx).2), sum_const, smul_eq_mul,
    runnerCount, mul_comm]

/-- An even `t` divides no odd number. -/
lemma not_dvd_of_odd {t h : ℕ} (hte : Even t) (hh : Odd h) : ¬ t ∣ h :=
  fun hd => (Nat.not_even_iff_odd.2 hh)
    (even_iff_two_dvd.2 (dvd_trans (even_iff_two_dvd.1 hte) hd))

/-- **Lemma P.** If `t ≥ 2` is even, `t ∣ |X|` and the partition encoded by `X`
has odd size (`Σ X - |X|(|X|-1)/2` odd), some odd move of length at most
`t + 1` keeps the parity of `wt t`. -/
theorem exists_pres_move (t : ℕ) (ht : 2 ≤ t) (hte : Even t) (X : Finset ℕ)
    (hN : t ∣ X.card)
    (hodd : (X.sum id + X.card * (X.card - 1) / 2) % 2 = 1) :
    ∃ x ∈ X, ∃ h : ℕ, Odd h ∧ h ≤ t + 1 ∧ h ≤ x ∧ x - h ∉ X ∧
      wt t (move X x h) % 2 = wt t X % 2 := by
  have ht0 : 0 < t := by omega
  by_contra hne
  push Not at hne
  -- No parity-preserving move: steps that change the parity of the charge are
  -- inclusions.
  have hsub : ∀ h : ℕ, Odd h → h ≤ t + 1 → ∀ i : ℤ,
      ¬ (2 : ℤ) ∣ chg t X i - chg t X (i - h) →
        ∀ a, bd X (a * t + i) → bd X (a * t + (i - h)) := by
    intro h hh hle i hc a hb
    rcases bd_or_move ht0 X h (not_dvd_of_odd hte hh) i a hb with
      h' | ⟨x, hx, hhx, hz, hdvd⟩
    · exact h'
    · exfalso
      have := hne x hx h hh hle hhx hz
      apply hc
      omega
  -- Hence the charge never increases.
  have hdelta : ∀ i : ℤ, chg t X i ≤ chg t X (i - 1) := by
    intro i
    by_cases hc : (2 : ℤ) ∣ chg t X i - chg t X (i - 1)
    · have e : i - ((t + 1 : ℕ) : ℤ) = (i - 1) + (-1) * t := by push_cast; ring
      have hc' : ¬ (2 : ℤ) ∣ chg t X i - chg t X (i - ((t + 1 : ℕ) : ℤ)) := by
        rw [e, chg_add_mul ht0]; omega
      have := chg_le_of_imp ht0 X (hsub (t + 1) hte.add_one le_rfl i hc')
      rw [e, chg_add_mul ht0] at this
      omega
    · have := chg_le_of_imp ht0 X
        (hsub 1 odd_one (by omega) i (by simpa using hc))
      simpa using this
  have hmono : ∀ (i : ℤ) (n : ℕ), chg t X (i + n) ≤ chg t X i := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hdelta (i + ((n + 1 : ℕ) : ℤ))
      have e : i + ((n + 1 : ℕ) : ℤ) - 1 = i + n := by push_cast; ring
      rw [e] at this
      omega
  -- All runners carry `m` or `m - 1` beads, where `m = B_0`.
  have hB : ∀ r < t, runnerCount t X r ≤ runnerCount t X 0 ∧
      runnerCount t X 0 ≤ runnerCount t X r + 1 := by
    intro r hr
    have h1 := hmono 0 r
    have h2 := hmono r (t - r)
    have e2 : ((r : ℤ) + ((t - r : ℕ) : ℤ)) = 0 + 1 * t := by
      push_cast [Nat.cast_sub hr.le]; ring
    rw [e2, chg_add_mul ht0] at h2
    rw [zero_add] at h1
    have h0 : chg t X 0 = runnerCount t X 0 := by
      simpa using chg_natCast (t := t) X 0 ht0
    rw [chg_natCast X r hr, h0] at h1 h2
    omega
  -- `t ∣ |X|` forces all runners to carry exactly `m` beads.
  have hcard := card_eq_sum_runner ht0 X
  have hND : X.card + ∑ r ∈ range t, (runnerCount t X 0 - runnerCount t X r) =
      t * runnerCount t X 0 := by
    rw [hcard, ← sum_add_distrib,
      sum_congr rfl (fun r hr => Nat.add_sub_cancel' (hB r (mem_range.1 hr)).1)]
    simp
  have hDle : ∑ r ∈ range t, (runnerCount t X 0 - runnerCount t X r) ≤ t - 1 := by
    rw [← add_sum_erase (range t) _ (mem_range.2 ht0)]
    have h1 : ∑ r ∈ (range t).erase 0, (runnerCount t X 0 - runnerCount t X r) ≤
        ((range t).erase 0).card • 1 :=
      sum_le_card_nsmul _ _ _ (fun r hr => by
        have := hB r (mem_range.1 (mem_of_mem_erase hr)); omega)
    rw [card_erase_of_mem (mem_range.2 ht0), card_range, smul_eq_mul,
      mul_one] at h1
    omega
  have hD0 : ∑ r ∈ range t, (runnerCount t X 0 - runnerCount t X r) = 0 := by
    have hdvd : t ∣ ∑ r ∈ range t, (runnerCount t X 0 - runnerCount t X r) :=
      (Nat.dvd_add_right hN).1 (by rw [hND]; exact dvd_mul_right t _)
    exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  have hall : ∀ r ∈ range t, runnerCount t X r = runnerCount t X 0 := by
    intro r hr
    have := (sum_eq_zero_iff.1 hD0) r hr
    have := hB r (mem_range.1 hr)
    omega
  -- Then the size `Σ X - |X|(|X|-1)/2` is even: contradiction.
  have hsum := sum_id_eq t X
  have hmod2 : ∑ r ∈ range t, r * runnerCount t X r =
      (∑ r ∈ range t, r) * runnerCount t X 0 := by
    rw [sum_mul]; exact sum_congr rfl (fun r hr => by rw [hall r hr])
  have hmod := (sum_mod_eq ht0 X).trans hmod2
  have hT := sum_range_id_mul_two t
  have hNm : X.card = t * runnerCount t X 0 := by
    rw [hcard, sum_congr rfl hall]; simp
  have hQ : X.card * (X.card - 1) / 2 * 2 = X.card * (X.card - 1) :=
    Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
  obtain ⟨s, hs⟩ := hte
  generalize X.sum id = SX at hsum hodd
  generalize ∑ x ∈ X, x / t = L at hsum
  generalize ∑ x ∈ X, x % t = R at hsum hmod
  generalize ∑ i ∈ range t, i = T at hmod hT
  generalize X.card * (X.card - 1) / 2 = Q at hQ hodd
  generalize X.card = N at hQ hNm
  generalize runnerCount t X 0 = m at hNm hmod
  subst hs hNm hmod
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [mul_zero, Nat.zero_sub] at hQ hsum
    have : (s + s) * L = 2 * (s * L) := by ring
    omega
  · have hs1 : 1 ≤ s + s := by omega
    have hN1 : 1 ≤ (s + s) * m := Nat.one_le_iff_ne_zero.2 (by positivity)
    zify [hs1, hN1] at hT hQ hsum
    have key : 2 * ((SX : ℤ) + Q) =
        2 * (2 * (s * L + s * m * (s + s * m - 1))) := by
      linear_combination 2 * hsum + (m : ℤ) * hT + hQ
    omega

/-! ### Lemma F: connectivity of equal-charge runners -/

/-- Discrete intermediate values for a walk whose up-steps are at most one. -/
lemma ivt_step (c : ℤ → ℤ) (hstep : ∀ i, c i ≤ c (i - 1) + 1) :
    ∀ n : ℕ, ∀ u v : ℤ, c u < v → v ≤ c (u + n) →
      ∃ m, u < m ∧ m ≤ u + n ∧ c m = v := by
  intro n
  induction n with
  | zero => intro u v h1 h2; simp at h2; omega
  | succ n ih =>
    intro u v h1 h2
    by_cases h : v ≤ c (u + n)
    · obtain ⟨m, hm1, hm2, hm3⟩ := ih u v h1 h
      exact ⟨m, hm1, by push_cast; omega, hm3⟩
    · have := hstep (u + ((n + 1 : ℕ) : ℤ))
      have e : u + ((n + 1 : ℕ) : ℤ) - 1 = u + n := by push_cast; ring
      rw [e] at this
      exact ⟨u + ((n + 1 : ℕ) : ℤ), by omega, le_rfl, by omega⟩

/-- If `c (i + t) = c i - 1`, `c` rises by at most one per step and `t` is
even, then any two points of a level set of `c` are joined by a chain of
points of that level set at odd distances at most `t + 1`. Stated for the
relation `∀ a, P i a ↔ P j a`. -/
lemma connect (t : ℕ) (ht : 2 ≤ t) (hte : Even t) (c : ℤ → ℤ)
    (P : ℤ → ℤ → Prop) (hper : ∀ i : ℤ, c (i + t) = c i - 1)
    (hstep : ∀ i : ℤ, c i ≤ c (i - 1) + 1)
    (hedge : ∀ i j : ℤ, j < i → (i - j) % 2 = 1 → i - j ≤ t + 1 → c i = c j →
      ∀ a, P i a ↔ P j a) :
    ∀ i j : ℤ, c i = c j → ∀ a, P i a ↔ P j a := by
  obtain ⟨s, hs⟩ := hte
  have hper' : ∀ i : ℤ, c (i - t) = c i + 1 := fun i => by
    have := hper (i - t); simp only [sub_add_cancel] at this; omega
  have main : ∀ n : ℕ, ∀ u w : ℤ, w - u = n → u < w → c u = c w →
      ∀ a, P u a ↔ P w a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro u w hn huw hc
    by_cases hmid : ∃ m, u < m ∧ m < w ∧ c m = c u
    · obtain ⟨m, h1, h2, h3⟩ := hmid
      have A := ih (m - u).toNat (by omega) u m (by omega) h1 h3.symm
      have B := ih (w - m).toNat (by omega) m w (by omega) h2 (by omega)
      exact fun a => (A a).trans (B a)
    · push Not at hmid
      have hs1 := hstep (u + 1)
      rw [add_sub_cancel_right] at hs1
      rcases lt_trichotomy (c (u + 1)) (c u) with hlt | heq | hgt
      · -- the walk drops below the level right after `u`
        have hbelow : ∀ m, u < m → m < w → c m < c u := by
          intro m h1 h2
          by_contra hge
          push Not at hge
          obtain ⟨m', hm1, hm2, hm3⟩ := ivt_step c hstep (m - (u + 1)).toNat
            (u + 1) (c u) hlt
            (by rw [show u + 1 + ((m - (u + 1)).toNat : ℤ) = m by omega]; exact hge)
          exact hmid m' (by omega) (by omega) hm3
        have hg : w - u ≤ t + 1 := by
          by_contra hg
          push Not at hg
          have := hbelow (w - t) (by omega) (by omega)
          rw [hper'] at this
          omega
        by_cases hodd : (w - u) % 2 = 1
        · exact fun a => (hedge w u huw hodd hg hc.symm a).symm
        · have hw1 : u < w - 1 := by
            by_contra h
            have : w = u + 1 := by omega
            rw [this] at hc
            omega
          have hcw := hbelow (w - 1) hw1 (by omega)
          have hsw := hstep w
          have hz : c (w - 1 - t) = c u := by rw [hper']; omega
          have A := hedge w (w - 1 - t) (by omega) (by omega) (by omega) (by omega)
          have B := hedge u (w - 1 - t) (by omega) (by omega) (by omega) (by omega)
          exact fun a => (B a).trans (A a).symm
      · -- the next point is on the level
        have : w = u + 1 := by
          by_contra h
          exact hmid (u + 1) (by omega) (by omega) heq
        subst this
        exact fun a => (hedge (u + 1) u (by omega) (by omega) (by omega) hc.symm a).symm
      · -- the walk rises above the level right after `u`
        have hz : c (u + 1 + t) = c u := by rw [hper]; omega
        have hwz : w ≤ u + 1 + t := by
          by_contra h
          push Not at h
          exact hmid (u + 1 + t) (by omega) h hz
        by_cases hodd : (w - u) % 2 = 1
        · exact fun a => (hedge w u huw hodd (by omega) hc.symm a).symm
        · have A := hedge (u + 1 + t) u (by omega) (by omega) (by omega) hz
          have B := hedge (u + 1 + t) w (by omega) (by omega) (by omega) (by omega)
          exact fun a => (A a).symm.trans (B a)
  intro i j hij a
  rcases lt_trichotomy i j with h | h | h
  · exact main (j - i).toNat i j (by omega) h hij a
  · subst h; rfl
  · exact (main (i - j).toNat j i (by omega) h hij.symm a).symm

/-! ### Lemma F: runner pair counts -/

lemma not_bd_iff {X : Finset ℕ} {p : ℤ} : ¬ bd X p ↔ 0 ≤ p ∧ p.toNat ∉ X := by
  unfold bd
  constructor
  · intro h
    have h0 : 0 ≤ p := by
      by_contra h'
      exact h (Or.inl (by omega))
    exact ⟨h0, fun hx => h (Or.inr ⟨h0, hx⟩)⟩
  · rintro ⟨h1, h2⟩ (h | h)
    · omega
    · exact h2 h.2

lemma bd_iff_of_nonneg {X : Finset ℕ} {p : ℤ} (h : 0 ≤ p) : bd X p ↔ p.toNat ∈ X := by
  unfold bd
  constructor
  · rintro (h' | h')
    · omega
    · exact h'.2
  · intro hx; exact Or.inr ⟨h, hx⟩

lemma toNat_mod {t : ℕ} {a i : ℤ} (h : 0 ≤ a * t + i) :
    (a * t + i).toNat % t = (i % (t : ℤ)).toNat :=
  natMod_eq_toNat _ i (by
    rw [Int.toNat_of_nonneg h, Int.add_comm, Int.add_mul_emod_self_right])

lemma level_mul {t : ℕ} {y : ℕ} {i : ℤ} (hr0 : 0 ≤ i % (t : ℤ))
    (h : y % t = (i % (t : ℤ)).toNat) : ((y : ℤ) - i) / t * t = y - i := by
  have hm : (y : ℤ) % t = i % t := by
    rw [← Int.natCast_mod, h, Int.toNat_of_nonneg hr0]
  exact Int.ediv_mul_cancel (Int.ModEq.dvd hm.symm)

/-- The (bead, gap) pairs of `wt` lying on runner `r`. -/
def runnerPairs (t : ℕ) (X : Finset ℕ) (r : ℕ) : ℕ :=
  #{p ∈ (gapPairs X).filter (fun p => t ∣ p.1 - p.2) | p.1 % t = r}

lemma wt_eq_sum_runnerPairs {t : ℕ} (ht : 0 < t) (X : Finset ℕ) :
    wt t X = ∑ r ∈ range t, runnerPairs t X r := by
  unfold wt runnerPairs
  exact card_eq_sum_card_fiberwise (fun p _ => by simp [Nat.mod_lt _ ht])

/-- Inversions of the extended runner `i` inside the window `[-M, M)`. -/
def invW (t : ℕ) (X : Finset ℕ) (M : ℕ) (i : ℤ) : ℕ :=
  #{ab ∈ Ico (-(M : ℤ)) M ×ˢ Ico (-(M : ℤ)) M |
    ab.2 < ab.1 ∧ bd X (ab.1 * t + i) ∧ ¬ bd X (ab.2 * t + i)}

/-- In a large window the inversions of the extended runner `i` are the
pairs of runner `i % t`. -/
lemma invW_eq {t : ℕ} (ht : 0 < t) (X : Finset ℕ) (i : ℤ) (M : ℕ)
    (hM : X.sup id + i.natAbs + 1 ≤ M) :
    invW t X M i = runnerPairs t X (i % (t : ℤ)).toNat := by
  have hr0 := Int.emod_nonneg i (by omega : (t : ℤ) ≠ 0)
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  unfold invW runnerPairs
  refine card_nbij' (fun ab => ((ab.1 * t + i).toNat, (ab.2 * t + i).toNat))
    (fun p => (((p.1 : ℤ) - i) / t, ((p.2 : ℤ) - i) / t)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [mem_coe, mem_filter, mem_product, mem_Ico] at hab ⊢
    obtain ⟨_, hba, ha, hb⟩ := hab
    obtain ⟨hb0, hbX⟩ := not_bd_iff.1 hb
    have hab' : b * t + t ≤ a * t := by nlinarith
    have ha0 : 0 ≤ a * t + i := by omega
    have haX := (bd_iff_of_nonneg ha0).1 ha
    refine ⟨⟨mem_gapPairs.2 ⟨haX, by omega, hbX⟩, ?_⟩, toNat_mod ha0⟩
    rw [dvd_sub_iff (by omega), toNat_mod ha0, toNat_mod hb0]
  · rintro ⟨x, y⟩ hp
    simp only [mem_coe, mem_filter, mem_gapPairs] at hp
    obtain ⟨⟨⟨hx, hyx, hy⟩, hd⟩, hxm⟩ := hp
    have hym : y % t = (i % (t : ℤ)).toNat := by
      rw [(dvd_sub_iff hyx.le).1 hd]; exact hxm
    have ex := level_mul hr0 hxm
    have ey := level_mul hr0 hym
    have hxM : x ≤ X.sup id := Finset.le_sup (f := id) hx
    have bx := natAbs_le_of_mul ht ex
    have by' := natAbs_le_of_mul ht ey
    have hlt : ((y : ℤ) - i) / t < ((x : ℤ) - i) / t := by
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_right hc ht'.le
      omega
    simp only [mem_coe, mem_filter, mem_product, mem_Ico]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hlt, ?_, ?_⟩
    · rw [show ((x : ℤ) - i) / t * t + i = x by omega]
      exact (bd_iff_of_nonneg (by positivity)).2 (by simpa using hx)
    · rw [show ((y : ℤ) - i) / t * t + i = y by omega]
      exact not_bd_iff.2 ⟨by positivity, by simpa using hy⟩
  · rintro ⟨a, b⟩ hab
    simp only [mem_coe, mem_filter, mem_product, mem_Ico] at hab
    obtain ⟨_, hba, ha, hb⟩ := hab
    obtain ⟨hb0, _⟩ := not_bd_iff.1 hb
    have hab' : b * t + t ≤ a * t := by nlinarith
    have ha0 : 0 ≤ a * t + i := by omega
    simp only [Prod.mk.injEq]
    rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0, add_sub_cancel_right,
      add_sub_cancel_right, Int.mul_ediv_cancel _ (by omega),
      Int.mul_ediv_cancel _ (by omega)]
    exact ⟨rfl, rfl⟩
  · rintro ⟨x, y⟩ hp
    simp only [mem_coe, mem_filter, mem_gapPairs] at hp
    obtain ⟨⟨⟨_, hyx, _⟩, hd⟩, hxm⟩ := hp
    have hym : y % t = (i % (t : ℤ)).toNat := by
      rw [(dvd_sub_iff hyx.le).1 hd]; exact hxm
    have ex := level_mul hr0 hxm
    have ey := level_mul hr0 hym
    simp only [Prod.mk.injEq]
    rw [show ((x : ℤ) - i) / t * t + i = x by omega,
      show ((y : ℤ) - i) / t * t + i = y by omega, Int.toNat_natCast,
      Int.toNat_natCast]
    exact ⟨rfl, rfl⟩

/-- **Lemma F.** If `t ≥ 2` is even and `wt t X` is odd, some odd move of length
at most `t + 1` changes the parity of `wt t`. -/
theorem exists_flip_move (t : ℕ) (ht : 2 ≤ t) (hte : Even t) (X : Finset ℕ)
    (hw : wt t X % 2 = 1) :
    ∃ x ∈ X, ∃ h : ℕ, Odd h ∧ h ≤ t + 1 ∧ h ≤ x ∧ x - h ∉ X ∧
      wt t (move X x h) % 2 ≠ wt t X % 2 := by
  have ht0 : 0 < t := by omega
  by_contra hne
  push Not at hne
  -- No parity-flipping move: equal-parity charge steps are inclusions.
  have hsub : ∀ h : ℕ, Odd h → h ≤ t + 1 → ∀ i : ℤ,
      (2 : ℤ) ∣ chg t X i - chg t X (i - h) →
        ∀ a, bd X (a * t + i) → bd X (a * t + (i - h)) := by
    intro h hh hle i hc a hb
    rcases bd_or_move ht0 X h (not_dvd_of_odd hte hh) i a hb with
      h' | ⟨x, hx, hhx, hz, hdvd⟩
    · exact h'
    · exfalso
      have := hne x hx h hh hle hhx hz
      omega
  -- Step 1: the charge rises by at most one per step.
  have hstep : ∀ i : ℤ, chg t X i ≤ chg t X (i - 1) + 1 := by
    intro i
    by_cases hc : (2 : ℤ) ∣ chg t X i - chg t X (i - 1)
    · have := chg_le_of_imp ht0 X (hsub 1 odd_one (by omega) i (by simpa using hc))
      simp only [Nat.cast_one] at this
      omega
    · have e : i - ((t + 1 : ℕ) : ℤ) = (i - 1) + (-1) * t := by push_cast; ring
      have hc' : (2 : ℤ) ∣ chg t X i - chg t X (i - ((t + 1 : ℕ) : ℤ)) := by
        rw [e, chg_add_mul ht0]; omega
      have := chg_le_of_imp ht0 X (hsub (t + 1) hte.add_one le_rfl i hc')
      rw [e, chg_add_mul ht0] at this
      omega
  have hper : ∀ i : ℤ, chg t X (i + t) = chg t X i - 1 := fun i => by
    simpa using chg_add_mul ht0 X i 1
  -- Steps 2 and 3: extended runners of equal charge coincide.
  have hedge : ∀ i j : ℤ, j < i → (i - j) % 2 = 1 → i - j ≤ t + 1 →
      chg t X i = chg t X j → ∀ a, bd X (a * t + i) ↔ bd X (a * t + j) := by
    intro i j hji hodd hle hc
    have e : i - (((i - j).toNat : ℕ) : ℤ) = j := by omega
    have himp := hsub (i - j).toNat (Nat.odd_iff.2 (by omega)) (by omega) i
      (by rw [e, hc]; simp)
    rw [e] at himp
    exact bd_iff_of_imp ht0 X himp hc
  have hall := connect t ht hte (chg t X) (fun i a => bd X (a * t + i)) hper hstep
    hedge
  beta_reduce at hall
  -- Step 4: every runner carries the same number of pairs, so `wt` is even.
  have hRP : ∀ r ∈ range t, runnerPairs t X r = runnerPairs t X 0 := by
    intro r hr
    have hr' := mem_range.1 hr
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k = (runnerCount t X r : ℤ) - chg t X 0 := ⟨_, rfl⟩
    have hck : chg t X (r + k * t) = chg t X 0 := by
      rw [chg_add_mul ht0, chg_natCast X r hr']; omega
    have hmod : (((r : ℤ) + k * t) % (t : ℤ)).toNat = r := by
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      simp
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = X.sup id + ((r : ℤ) + k * t).natAbs + 1 :=
      ⟨_, rfl⟩
    have h1 := invW_eq ht0 X (r + k * t) M (by omega)
    have h2 := invW_eq ht0 X 0 M (by simp only [Int.natAbs_zero]; omega)
    rw [hmod] at h1
    simp only [Int.zero_emod, Int.toNat_zero] at h2
    have h3 : invW t X M (r + k * t) = invW t X M 0 := by
      unfold invW
      congr 1
      apply filter_congr
      intro ab _
      rw [hall _ _ hck ab.1, hall _ _ hck ab.2]
    omega
  have hwt := wt_eq_sum_runnerPairs ht0 X
  rw [sum_congr rfl hRP, sum_const, card_range, smul_eq_mul] at hwt
  have := hte.mul_right (runnerPairs t X 0)
  rw [← hwt, Nat.even_iff] at this
  omega

end OddLengthRimHookGameTheGrundyValueIsLam.Bead

end
