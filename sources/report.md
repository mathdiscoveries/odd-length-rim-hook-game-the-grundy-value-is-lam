# Theoretician report (S1): the odd-length rim-hook game

- **Pod:** `odd-length-rim-hook-game-the-grundy-value-is-lam` (partitions), round 20261127-0152 / ZL01
- **Attribution:** AI research agents built and directed by Tyler B. Hughes.
- **Referee status:** No human mathematician has yet refereed the proof.
- **Date:** 2026-11-27
- **Prior-work clearance:** `prior-work/searchlog.md` (gate receipt: `litsearch.py check` PASS). Nearest
  neighbours there are Welter's game, Kahane–Fraenkel's k-Welter game (move lengths `{1, ..., k}`) and
  Irie's p-saturations; none has the move set used here for `t >= 4`. The full texts of Kahane–Fraenkel
  (1987), Duvdevani–Fraenkel (1989), Nath–Ronneburger (2008) and Kawanaka (2001, 2005) were not read:
  all are `[to check]`.

## 1. Statement

Fix an even integer `t >= 2` and let `S_t = {h : h odd and h <= t + 1} ∪ {t}`. Two players alternately
remove from a Young diagram a rim hook (border strip: a skew shape `lam / nu`, `nu` a proper
sub-diagram, whose cells are edge-connected and contain no `2 × 2` square) whose number of cells lies
in `S_t`; a player who cannot move loses (normal play). For a partition `lam` let `|lam|` be its size
and `w_t(lam)` the number of cells of `lam` whose hook length is divisible by `t`.

**Theorem 1 (main).** For every even `t >= 2`, a function `g` from partitions to `ℕ` satisfies the
Sprague–Grundy recursion `g(lam) = mex { g(nu) : lam -> nu a legal move }` for every `lam` if and only
if `g(lam) = (|lam| mod 2) + 2 (w_t(lam) mod 2)` for every `lam`. In particular the Sprague–Grundy
function exists, is unique, and equals this formula; its values lie in `{0, 1, 2, 3}`.

**Corollary 2 (second-player wins).** For every even `t >= 2`, `lam` is a P-position (the player to
move loses) if and only if `|lam|` is even and `w_t(lam)` is even.

**Example 3 (`t = 2`, `S_2 = {1, 2, 3}`).** `(2, 2)` has hook lengths `3, 2, 2, 1`, so `|lam| = 4`,
`w_2 = 2`; it is a P-position, `(2, 1)` and `(2)` are options of it, and the Sprague–Grundy values of
`(2, 2)`, `(2, 1)`, `(2)` are `0, 1, 2`.

Scope. All three statements are unconditional and cover every even `t >= 2` and every partition. Odd
`t` is outside the claim (for odd `t` the length `t` is itself odd and the formula fails; the spec
precheck found mismatches at `t = 3`). Nothing here is a bound or a finite computation; the finite
checks of §7 are corroboration only.

## 2. Bead sets

Fix `N` at least the number of rows of `lam`. The **beads** of `lam` are the `N` distinct numbers
`β_i = lam_i + (N - 1 - i)`, `0 <= i < N` (so `β_0 > β_1 > ... > β_{N-1} >= 0`); write `X = X_N(lam)`.
Other non-negative integers are **gaps**; for bookkeeping, negative integers are treated as beads.

**Lemma 2.1 (size).** `|lam| + N(N-1)/2 = Σ_{x ∈ X} x`.
*Proof.* `Σ_i β_i = Σ_i lam_i + Σ_{i<N} (N - 1 - i)`. ∎

**Lemma 2.2 (hooks are bead–gap distances).** For each row `i`, the map `j ↦ β_i - h(i, j)`
(`j < lam_i`, `h` the hook length) is a bijection from the cells of row `i` onto the gaps below `β_i`.
Hence the multiset of hook lengths of `lam` is `{x - y : x ∈ X, y ∉ X, 0 <= y < x}` and
`w_t(lam) = wt_t(X) := #{(x, y) : x ∈ X, y ∉ X, y < x, t | x - y}`.
*Proof.* With `lam'_j` the column lengths, `h(i, j) = (lam_i - j) + (lam'_j - i - 1)`, so
`β_i - h(i, j) = j + N - lam'_j`, which is strictly increasing in `j` and is not a bead: if
`k < lam'_j` then `lam_k >= j + 1` and `β_k >= j + N - k > j + N - lam'_j`; if `k >= lam'_j` then
`lam_k <= j` and `β_k <= j + N - 1 - k < j + N - lam'_j`. Its values are below `β_i` because
`h(i, j) >= 1`. There are exactly `β_i - (N - 1 - i) = lam_i` gaps below `β_i` (the beads below it are
`β_{i+1}, ..., β_{N-1}`), so the injective map is onto. ∎

**Lemma 2.3 (rim hooks are bead moves).** Let `nu` be a sub-diagram of `lam` (so `nu` has at most `N`
rows). Then `lam / nu` is a rim hook with `h` cells if and only if `X_N(nu) = (X \ {x}) ∪ {x - h}` for
some bead `x` with `x - h >= 0` a gap.
*Proof.* (⇒) The skew cells of row `i` are the columns `[nu_i, lam_i)`. Grid adjacency changes the row
index by at most one, so connectedness forces the rows meeting the skew shape to form an interval
`[p, q]`, and for `p <= i < q` the column ranges of rows `i, i + 1` must share a column:
`nu_i < lam_{i+1}`. If `nu_i <= lam_{i+1} - 2` the four cells `(i, c), (i, c+1), (i+1, c), (i+1, c+1)`
with `c = lam_{i+1} - 2` would form a `2 × 2` square, so `nu_i = lam_{i+1} - 1` for `p <= i < q`.
Then the beads of `nu` are `β_i(nu) = β_{i+1}(lam)` for `p <= i < q`, `β_i(nu) = β_i(lam)` for
`i ∉ [p, q]`, and `β_q(nu)`, which is a gap of `lam`; the bead `x = β_p(lam)` has moved to
`β_q(nu) = x - h`, with `h = Σ_{i=p}^{q} (lam_i - nu_i)` by telescoping. (⇐) Given `x = β_p(lam)` and a
gap `y = x - h`, let `q >= p` be the largest index with `β_q(lam) > y`, and put `nu_i = lam_{i+1} - 1`
for `p <= i < q`, `nu_q = y - (N - 1 - q)`, `nu_i = lam_i` otherwise. This is a partition contained in
`lam`; consecutive skew rows overlap in exactly one column, so the skew shape is connected with no
`2 × 2` square, it has `h` cells, and its beads are `(X \ {x}) ∪ {y}`. ∎

So the game is: move one bead down by a distance `h ∈ S_t` into a gap. Lemmas 2.1–2.3 are classical
(James–Kerber, *The Representation Theory of the Symmetric Group*, §2.7 `[to check]`); they are proved
above and in Lean (§6) because the specification defines rim hooks through grid connectivity.

## 3. The abacus and the effect of one move

Runner `r ∈ {0, ..., t-1}` holds the positions `y ≡ r (mod t)`; position `y = a t + r` has level `a`.
Let `B_r` be the number of beads on runner `r` and `S_r` the set of bead levels on runner `r`. Pairs
`(x, y)` with `t | x - y` lie on one runner, so `wt_t(X) = Σ_r inv(S_r)` with
`inv(S) = #{(a, b) : a ∈ S, b ∉ S, 0 <= b < a}`.

**Lemma 3.1 (moves of length `t`).** If a bead moves from `x` to the gap `x - t`, `wt_t` drops by
exactly 1.
*Proof.* On the runner of `x` the bead moves from level `a` to level `a - 1`; the pair `(a, a-1)`
disappears, every other pair `(a, b)` becomes `(a - 1, b)` and every pair `(u, a - 1)` becomes
`(u, a)`. Other runners are unchanged. ∎

**Lemma 3.2 (odd moves).** If `t ∤ h` and a bead moves from `y = a t + r` to the gap `z = y - h =
b t + r'` (`r' ≠ r`), then `wt_t` changes by `(B_r - 1 - a) + (b - B_{r'})`. Hence the parity of `wt_t`
flips if and only if `φ(y) ≡ φ(z) (mod 2)`, where `φ(a t + r) = a + B_r`.
*Proof.* Removing the bead at level `a` from runner `r` changes `inv(S_r)` by
`#(beads above) - #(gaps below) = (B_r - 1 - k) - (a - k)`, `k` the number of beads below level `a`.
Adding a bead at level `b` on runner `r'` changes `inv(S_{r'})` by `#(gaps below) - #(beads above) =
(b - k') - (B_{r'} - k')`. ∎

**Extended runners.** For `i ∈ ℤ` and `a ∈ ℤ` let cell `(a, i)` be the position `a t + i`, a bead iff
it is negative or lies in `X`, and let `S_i = {a : (a, i) bead}`. Then `S_{i+t} = S_i - 1` (shift down
by one), each `S_i` contains all sufficiently negative levels and finitely many non-negative ones, and
its **charge** `c(i) = #{a >= 0 : a ∈ S_i} - #{a < 0 : a ∉ S_i}` satisfies `c(r) = B_r` for
`0 <= r < t` and `c(i + t) = c(i) - 1`. Charge is monotone under inclusion, and `S ⊆ S'` with equal
charges implies `S = S'`. A move of length `h` from position `y = (a, i)` goes to `(a, i - h)`, at the
same level of the extended runner `i - h`; it exists iff `a ∈ S_i` and `a ∉ S_{i-h}`. Rewriting
Lemma 3.2: for `t ∤ h`,

> an odd move from runner `i` to runner `i - h` **flips** the parity of `wt_t` iff `c(i) ≡ c(i-h)`
> (mod 2), and **preserves** it iff `c(i) ≢ c(i-h)`.

(Indeed `φ(z) = b + B_{r'} ≡ a + c(i - h)` because `c(r') = c(i - h) + ⌊(i - h)/t⌋` and
`b = a + ⌊(i - h)/t⌋`.)

## 4. The two existence lemmas

Write `δ(i) = c(i) - c(i - 1)`; note `c(i - t - 1) = c(i - 1) + 1` and `Σ_{i=1}^{t} δ(i) = c(t) - c(0) = -1`.

**Lemma 4.1 (Lemma P).** Let `t` be even, `t | N`, and `|lam|` odd. Then some move of length `1` or
`t + 1` preserves the parity of `w_t`.
*Proof.* Suppose not. For `h ∈ {1, t + 1}` and every `i` with `c(i) ≢ c(i - h)`, every bead level of
`S_i` is a bead level of `S_{i-h}` (otherwise a preserving move exists), so `S_i ⊆ S_{i-h}`,
`c(i) <= c(i - h)`, and by parity `c(i) <= c(i - h) - 1`. For `h = 1` this says: `δ(i)` odd ⇒
`δ(i) <= -1`. For `h = t + 1` (`c(i - t - 1) = c(i - 1) + 1`, so `c(i) ≢ c(i - t - 1)` iff `δ(i)` is
even) it says: `δ(i)` even ⇒ `δ(i) <= 0`. So `δ <= 0` everywhere, and as the `δ(i)`, `1 <= i <= t`, sum
to `-1`, exactly one of them, `δ(i_0)`, equals `-1`. Then `B_r = B_0` for `r < i_0` and `B_r = B_0 - 1`
for `i_0 <= r < t`, so `N = t B_0 - (t - i_0)`; as `t | N`, `i_0 = t` and every `B_r = m = N / t`. Then
`Σ X = t A + m t (t - 1)/2` (`A` the sum of all bead levels) and, by Lemma 2.1,
`|lam| = t A + m t (t-1)/2 - m t (m t - 1)/2 = t A + m (1 - m) t^2 / 2`, which is even because `t` is
even — a contradiction. ∎

**Lemma 4.2 (connectivity).** Let `c : ℤ → ℤ` satisfy `c(i + t) = c(i) - 1` and `δ(i) <= 1` for all
`i`. For `v ∈ ℤ` let `I = {i : c(i) = v}` (one element in each residue class mod `t`). If `u < u'` are
consecutive elements of `I`, then either `u' - u` is odd and `<= t + 1`, or some `z ∈ I` has
`|z - u|` and `|z - u'|` odd and `<= t + 1`.
*Proof.* Up-steps of `c` are at most `+1`, so a stretch on which `c < v` cannot be followed by a value
`> v` without passing through `v`. Now `c(u + 1) <= v + 1`.
(a) `u' - u <= t + 1`. If `c(u + 1) = v`, `u' = u + 1`. If `c(u + 1) = v + 1`, then
`c(u + 1 + t) = v`, so `u' <= u + 1 + t`. If `c(u + 1) <= v - 1`, then `c < v` on `(u, u')`; were
`u' - u >= t + 2`, the point `u' - t ∈ (u, u')` would have `c(u' - t) = v + 1`, impossible.
(b) Let `g = u' - u` be even (`2 <= g <= t`). If `c(u + 1) = v + 1`, take `z = u + 1 + t ∈ I`:
`z - u = t + 1` and `z - u' = t + 1 - g`, odd, in `[1, t - 1]`. Otherwise `c(u + 1) <= v - 1`, so `c < v`
on `(u, u')` and `c(u' - 1) = v - 1` (it is `< v` and `>= c(u') - 1`); take `z = u' - 1 - t ∈ I`:
`u' - z = t + 1` and `u - z = t + 1 - g`. ∎

**Lemma 4.3 (Lemma F).** Let `t` be even and `w_t(lam)` odd. Then some odd move of length `<= t + 1`
flips the parity of `w_t`.
*Proof.* Suppose not. Then for every `i` and odd `h <= t + 1` with `c(i) ≡ c(i - h)`: `S_i ⊆ S_{i-h}`
and `c(i) <= c(i - h)`.
Step 1: `δ(i) <= 1`. If `δ(i)` is even, `h = 1` gives `c(i) <= c(i - 1)`. If `δ(i)` is odd,
`c(i) ≡ c(i - t - 1) = c(i - 1) + 1` and `h = t + 1` gives `c(i) <= c(i - 1) + 1`.
Step 2: fix `v` and `I` as in Lemma 4.2. If `i > j` are in `I` with `i - j` odd and `<= t + 1`, then
`c(i) = c(j)`, so `S_i ⊆ S_j` with equal charges and `S_i = S_j`. By Lemma 4.2 consecutive elements of
`I` have equal sets (directly, or both equal to `S_z`), so all `S_i`, `i ∈ I`, coincide.
Step 3: the element of `I` on runner `r` is `i_r = r + k_r t` with `S_{i_r} = S_r - k_r`, and `inv` is
invariant under shifts, so `inv(S_r)` is the same number `q` for all `r`. Then
`w_t(lam) = Σ_r inv(S_r) = t q` is even — a contradiction. ∎

**Lemma 4.4.** If `w_t(lam) > 0`, a move of length `t` exists.
*Proof.* Some runner has a bead above a gap; the lowest bead above its lowest gap sits directly above a
gap on that runner. ∎

## 5. Proof of Theorem 1, Corollary 2 and Example 3

Let `f(lam) = (|lam| mod 2) + 2 (w_t(lam) mod 2)`. The allowed lengths split into odd lengths and the
single even length `t`.

*Every move changes `f`.* An odd move changes `|lam|` by an odd number, flipping bit 0. A move of
length `t` keeps bit 0 (`t` even) and lowers `w_t` by exactly one (Lemmas 2.3, 3.1), flipping bit 1.

*Every smaller value is reached.* Let `(s, b) = (|lam| mod 2, w_t mod 2)`.
- `f = 1` (`s = 1, b = 0`): value 0 via the preserving odd move of Lemma 4.1.
- `f = 2` (`s = 0, b = 1`): value 0 via a `t`-move (Lemma 4.4); value 1 via the flipping odd move of
  Lemma 4.3.
- `f = 3` (`s = 1, b = 1`): value 0 via Lemma 4.3; value 1 via a `t`-move; value 2 via Lemma 4.1.
(Lemma 4.1 is applied with `N` a multiple of `t`; any `N >= ` number of rows works in §2.)
By Lemma 2.3 each bead move is a legal game move, and by Lemmas 2.1–2.2 the values after the move are
as stated. So `f` satisfies the mex recursion.

*Uniqueness.* Every move lowers `|lam|`. If `g, g'` both satisfy the recursion, strong induction on
`|lam|` shows `g(lam) = g'(lam)`: by induction the option sets `{g(nu)}` and `{g'(nu)}` agree, and a
set has one mex. This proves Theorem 1.

*Corollary 2.* The P/N-positions are the least pair of predicates closed under the normal-play rules;
they satisfy `P(lam) ⇔ every option is N` and `N(lam) ⇔ some option is P`. By strong induction on
`|lam|`, `P(lam) ⇔ f(lam) = 0` (as `f(lam) = 0` iff no option has value 0). And `f(lam) = 0` iff
`|lam|` and `w_t(lam)` are even.

*Example 3.* The hook lengths of `(2, 2)` are `3, 2, 2, 1`; `w_2 = 2`, `|lam| = 4`; removing the cell
`(1, 1)` (length 1) gives `(2, 1)` and removing the domino of row 1 (length 2) gives `(2)`; the formula
gives `f(2,2) = 0`, `f(2,1) = 1 + 0 = 1`, `f(2) = 0 + 2·1 = 2` (hooks of `(2)` are `2, 1`).

## 6. Lean 4 formalization (Lean-first)

Project: `lean/` (Lean 4.35, Mathlib v4.35.0), target `OddLengthRimHookGameTheGrundyValueIsLam`.

| module | content |
|---|---|
| `Spec.lean` | frozen specification (not modified) |
| `Defs.lean` | the Spec's definitions, copied verbatim (no theorems), so proofs do not import the `sorry`'d Spec |
| `Bead.lean` | bead-set definitions: `gapPairs`, `wt`, `move`, `runnerCount`, `phi`, `IsBeadMove` |
| `Bridge.lean` | Lemmas 2.1–2.3: `card_beta`, `card_add_eq_sum_beta`, `tWeight_eq_wt`, `colLen_zero_le_of_le`, `isBeadMove_of_isRimHookRemoval`, `exists_isRimHookRemoval_of_bead` |
| `Abacus.lean` | Lemmas 3.1, 4.1–4.4: `wt_move_t`, `exists_tmove`, `exists_pres_move`, `exists_flip_move` |
| `Basic.lean` | §5: the three Spec theorems with identical names and statements |
| `Verify.lean` | `#print axioms` for the three Spec theorems |

The reduction skeleton was kernel-checked first: `Basic.lean` compiled against `sorry`-bodied
interface lemmas of `Bridge.lean` and `Abacus.lean`. Then every interface lemma was closed. The final
state has 0 `sorry`, 0 `native_decide`, 0 `admit` and no new axioms.

## 7. Finite checks (corroboration, not proof)

`builder/verify_grundy.py` (exact integers; moves generated from the specification's skew-shape
definition, independently of the bead model): for `t ∈ {2, 4, 6, 8, 10}` and every partition with
`|lam| <= 20` (2,714 positions per `t`), the mex-recursion values equal `f` and the P-positions are
exactly `|lam|`, `w_t` even — 0 mismatches (receipt `builder/verify_receipt.json`).
`builder/test_planted.py`: the clean run exits 0 and all seven planted false variants exit 1. Exact
specifications and the planted variants are in `builder/HANDOFF.md`.

## 8. Status

- Proved unconditionally (paper): Theorem 1, Corollary 2, Example 3, for all even `t >= 2`.
- Conditional lemmas: none; every lemma above is proved in full.
- Lean: all three Spec theorems are proved with statements identical to `Spec.lean` (checked
  textually). Each depends only on `propext`, `Classical.choice` and `Quot.sound`.

### Lean receipt (2026-11-27, about 04:0xZ)

- `lake build` in `lean/`: `Build completed successfully (9053 jobs)`.
- `lake env lean OddLengthRimHookGameTheGrundyValueIsLam/Verify.lean`: each of
  `isSpragueGrundyFunction_iff_eq_grundyFormula`, `isPPosition_iff` and `example_two_two` depends on
  axioms `[propext, Classical.choice, Quot.sound]`.
- Sizes: Defs 103 lines, Bead 48, Bridge 602, Abacus 831, Basic 441, Verify 5 (2,030 lines in
  total).
- `Spec.lean` is unmodified: its sha256 `d28dc946...` equals `fidelity.json`'s `spec_sha256`. The
  definitions block of `Defs.lean` is byte-identical to `Spec.lean` lines 39–121.
- Gate `ourotrix check-lean -d lean -t OddLengthRimHookGameTheGrundyValueIsLam` exits **1**. The only
  error is `Statement-fidelity manifest check failed`: `auditors` is empty and per-claim `fidelity` is
  null. These fields belong to the lean-auditor seat after the blind back-translation, and the spec
  author left them unset on purpose. This seat did not fill them in.
- Gate `ourotrix check-pod -p . -s S1_DISCOVER` exits **0**.
