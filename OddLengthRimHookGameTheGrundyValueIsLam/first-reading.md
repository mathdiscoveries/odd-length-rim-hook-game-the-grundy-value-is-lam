# Blind Phase-1 first reading: `OddLengthRimHookGameTheGrundyValueIsLam` (spec module `Challenge`)

**Canonical packet SHA-256:** `c8c00086fdebf984430b9e040b8ae31ccd6302a1aa36155d539acbbf4d8fa757`

Computed as `sha256(json.dumps(json.load(open('fidelity-packet.json')), sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode('utf-8'))`.

- Seat: `claude-opus-5-5`, family `anthropic`, blind Phase 1.
- Input: `fidelity-packet.json` only (schema 1, 11 definitions, 3 theorems, 1 flagged footgun). I read no other document. Everything below is about what the printed Lean terms say.
- Statement hashes recomputed from the packet strings (UTF-8 SHA-256). All three match the recorded `statement_sha256` values (listed per theorem below).
- Optional sanity check: `sanity_check.py` in this folder is a literal Python model of every definition. Its output is in `sanity_check.out` (all 508 diagrams with |μ| ≤ 14, run time 0.83 s). Results are cited inline.

## 0. Conventions and library constants the packet relies on but does not define

The packet defines only the 11 namespace-local declarations. The statements also use these library constants, which I read with their standard Mathlib meanings:

| Constant | Reading used |
|---|---|
| `YoungDiagram` | A structure holding `cells : Finset (ℕ × ℕ)` that is a lower set in the componentwise order. Cells are `(i, j)` = (row, column), **0-based**, and `(0,0)` is the corner. |
| `ν < μ` on `YoungDiagram` | Strict inclusion of cell sets (the `SetLike`/lattice order). `⊥` is the empty diagram. |
| `μ.rowLens` | The list of row lengths `[rowLen 0, rowLen 1, …]`, weakly decreasing and all positive. It determines `μ` uniquely (Mathlib's `equivListRowLens`). |
| `μ.card` | **Not defined in the packet.** It pretty-prints as the generalized field `YoungDiagram.card μ`. I read it as the number of cells, `μ.cells.card`. See open item O1. |
| `SimpleGraph.hasse ℕ` | `a ~ b ↔ a ⋖ b ∨ b ⋖ a`. On ℕ this means `b = a + 1` or `a = b + 1`, so it is the infinite path graph. |
| `G □ H` (box product) | `(a,b) ~ (c,d) ↔ (G.Adj a c ∧ b = d) ∨ (H.Adj b d ∧ a = c)`. |
| `SimpleGraph.induce s G` | The induced subgraph on the subtype `↥s`. |
| `.Connected` | Preconnected **and** `Nonempty` vertex type. So the empty induced graph is *not* connected. |
| `Odd`, `Even`, `∣` on ℕ | Standard: `Even n ↔ ∃ r, n = r + r`; `0 ∣ n ↔ n = 0`. |
| `{x ∈ s \| p x}` | `Finset.filter`. `\` on `Finset` is set difference. |

**No subtraction or division appears anywhere** in the 11 definition bodies or the 3 statements. I checked this with a scan of the packet strings for `-`, `∸`, `−` and `/`. The only arithmetic is `+`, `*`, `≤`, `<`, `∣` and `% 2`. The ℕ truncated-subtraction trap therefore cannot arise.

**Transpose invariance.** `gridGraph`, `NoTwoByTwo` and the value of `hookLength` on cells of `μ` are all symmetric under `(i,j) ↦ (j,i)`. So is everything built on them except `rowLens` in the example. The whole development is therefore insensitive to a row/column convention mix-up. The example's diagrams are either self-conjugate (`[2,2]`, `[2,1]`) or, in the case of `[2]` versus its transpose `[1,1]`, have the same claimed `g`-value (2) and the same kind of move (a length-2 domino removal; both are listed as legal moves from `[2,2]` in `sanity_check.out`).

## 1. Definitions (all 11)

### 1.1 `gridGraph : SimpleGraph (ℕ × ℕ) := hasse ℕ □ hasse ℕ`

Literal reading: `(a,b) ~ (c,d)` iff the two cells differ by exactly 1 in exactly one coordinate. This is the standard 4-neighbour (edge-sharing, "rookwise") grid on ℕ × ℕ, with no diagonal adjacency, no self-loops and no wraparound.

- Trap check: diagonal-only contact does not count as connection. For example, `{(0,1),(1,0)}` is disconnected. This matches the standard requirement that a border strip be edge-connected.

### 1.2 `NoTwoByTwo (S : Finset (ℕ × ℕ)) : Prop`

`∀ i j : ℕ, ¬((i,j) ∈ S ∧ (i,j+1) ∈ S ∧ (i+1,j) ∈ S ∧ (i+1,j+1) ∈ S)`.

Literal reading: `S` contains no full 2 × 2 block anywhere in ℕ × ℕ.

- The offsets are `+1` from the top-left corner, so blocks touching row 0 or column 0 are covered and nothing underflows.
- Vacuity check: the predicate is true of `∅` and of any set with no 2 × 2 block. It is false for, for example, the full `[2,2]` diagram. That case occurs in the example, which correctly has no length-4 move from `[2,2]`.

### 1.3 `IsRimHookRemoval (μ ν : YoungDiagram) : Prop`

`ν < μ ∧ (induce ↑(μ.cells \ ν.cells) gridGraph).Connected ∧ NoTwoByTwo (μ.cells \ ν.cells)`.

Literal reading: `ν` is a Young diagram strictly inside `μ`, and the skew shape `μ/ν` is nonempty, edge-connected and free of 2 × 2 blocks. This is the textbook definition of a rim hook (border strip, ribbon).

- **Skew-shape validity is automatic.** `ν` is quantified as a `YoungDiagram`, so `ν.cells` is a lower set contained in `μ.cells`. That makes `μ.cells \ ν.cells` convex and a genuine skew shape. No extra "the result is a diagram" clause is needed.
- **Empty difference.** `ν < μ` already forces `μ.cells \ ν.cells ≠ ∅`. Separately, `Connected` on an empty vertex type is false. So `ν = μ` is excluded twice, and connectivity is never evaluated vacuously.
- `Finset.sdiff`: because `ν.cells ⊆ μ.cells`, `(μ.cells \ ν.cells).card = μ.card − ν.card` holds as a true identity. The definition uses the card of the difference directly, never ℕ subtraction.
- Empirical check (`sanity_check.out`): for all 508 diagrams with |μ| ≤ 14, the multiset of lengths of the `ν` satisfying this literal predicate equals the multiset of hook lengths of `μ`. That is the classical bijection between rim hooks and cells. The encoding therefore yields exactly the standard rim hooks on every tested diagram.

### 1.4 `IsAllowedLength (t h : ℕ) : Prop := Odd h ∧ h ≤ t + 1 ∨ h = t`

**Parsing.** `∧` (precedence 35) binds tighter than `∨` (precedence 30). The pretty-printer emits no parentheses, so the term is `(Odd h ∧ h ≤ t + 1) ∨ h = t`.

Literal reading: `h` is allowed iff `h` is odd and at most `t+1`, **or** `h` is exactly `t`. For even `t ≥ 2` the allowed set is `{1, 3, …, t−1} ∪ {t, t+1}`:

| `t` | allowed lengths |
|---|---|
| 2 | {1, 2, 3} |
| 4 | {1, 3, 4, 5} |
| 6 | {1, 3, 5, 6, 7} |
| 8 | {1, 3, 5, 7, 8, 9} |

- **Adversarial note.** The move set is *not* purely odd-length. Exactly one even length, `h = t`, is allowed. The declaration namespace mentions "odd-length", so Phase 2 must confirm that the informal game also permits the length-`t` move. Without that disjunct the theorems would be about a different game.
- **Sensitivity.** I also tested the hypothetical alternative parse `Odd h ∧ (h ≤ t+1 ∨ h = t)`, which is *not* what the packet says. Under it the Grundy formula fails for t = 2, 4, 6, with 268, 268 and 258 mismatches respectively among |μ| ≤ 14. So the theorems really depend on the `h = t` disjunct, and the printed parse is the one under which they hold.
- `h = 0` is never allowed when `t ≥ 2`, since `Odd 0` is false and `0 ≠ t`. In any case `IsRimHookRemoval` already forces `h ≥ 1`.

### 1.5 `IsMove (t : ℕ) (μ ν : YoungDiagram) : Prop`

`IsRimHookRemoval μ ν ∧ IsAllowedLength t (μ.cells \ ν.cells).card`.

Literal reading: one move takes `μ` to `ν` by removing one rim hook whose length (its number of cells) is allowed by 1.4.

- **Well-foundedness.** `IsMove t μ ν → ν < μ → ν.card < μ.card`, so every play is finite.
- **Finite branching.** Each `μ` has only finitely many sub-diagrams.

### 1.6 `hookLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ`

`#{d ∈ μ.cells | d.1 = c.1 ∧ c.2 ≤ d.2} + #{d ∈ μ.cells | d.2 = c.2 ∧ c.1 < d.1}`.

Literal reading: the first count is the cells in `c`'s row at or to the right of `c`, which is arm + 1 (it includes `c` itself when `c ∈ μ`). The second count is the cells in `c`'s column strictly below `c`, which is the leg. So for `c ∈ μ` the value is `arm + leg + 1`, the standard hook length.

- **The `≤` / `<` asymmetry is correct.** It counts `c` exactly once. With `≤` in both filters the result would be hook+1; with `<` in both it would be hook−1. The example's values (3, 2, 2, 1 on `[2,2]`) confirm "exactly once".
- **Off-diagram behaviour.** If `c ∉ μ`, the lower-set property makes both counts 0, so `hookLength μ c = 0`. This value is never consulted, because `tWeight` filters over `c ∈ μ.cells`.
- **0-based coordinates.** The example's `hookLength μ (0,0) = 3` pins this. Under 1-based coordinates `(0,0) ∉ μ` and the value would be 0.

### 1.7 `tWeight (t : ℕ) (μ : YoungDiagram) : ℕ := #{c ∈ μ.cells | t ∣ hookLength μ c}`

Literal reading: the number of cells of `μ` whose hook length is divisible by `t`.

- Edge values of `t`:
  - `t = 1` gives `|μ|`.
  - `t = 0` gives 0, because hook lengths on cells are at least 1 and `0 ∣ n ↔ n = 0`.
  - Both values are excluded by the theorems' hypothesis `2 ≤ t`.
- Classically this count equals the `t`-weight (the number of successive `t`-hook removals down to the `t`-core). Empirical confirmation for t ∈ {2, 3, 4, 6} on all 508 diagrams with |μ| ≤ 14 is in `sanity_check.out`. The Lean statements, however, use only the literal count, so that classical identity is not part of what is claimed.
- `∣` is `Dvd.dvd`, not `%`, so no modulo footgun arises here.

### 1.8 `grundyFormula (t : ℕ) (μ : YoungDiagram) : ℕ := μ.card % 2 + 2 * (tWeight t μ % 2)`

**Parsing.** `%` and `*` both have precedence 70 and are left-associative; `+` has precedence 65. The printed explicit parentheses give the term `(μ.card % 2) + (2 * (tWeight t μ % 2))`.

Literal reading: a two-bit number. The low bit is the parity of `|μ|` and the high bit is the parity of `tWeight t μ`. Its value is always in `{0, 1, 2, 3}`, and it is 0 iff both parities are even. (Footgun assessment in §3.)

### 1.9 `IsMex (s : Set ℕ) (m : ℕ) : Prop := m ∉ s ∧ ∀ k < m, k ∈ s`

Literal reading: `m` is the least natural number not in `s`. This is the standard minimum excludant.

- **Uniqueness.** If `m < m'` were both mexes, then `m ∈ s` by the second clause for `m'`, contradicting the first clause for `m`.
- **Existence.** A mex exists iff `s ≠ Set.univ`. Option sets here are finite, so a mex always exists.
- `IsMex ∅ m ↔ m = 0`.

### 1.10 `IsSpragueGrundyFunction (t : ℕ) (g : YoungDiagram → ℕ) : Prop`

`∀ μ, IsMex {n | ∃ ν, IsMove t μ ν ∧ g ν = n} (g μ)`.

Literal reading: for **every** diagram `μ`, `g μ` is the mex of the `g`-values of `μ`'s options. These are exactly the Sprague–Grundy recursion equations, imposed globally.

- Because moves are well-founded (1.5) with finite option sets, exactly one such `g` exists for each `t`. Existence follows by well-founded recursion and uniqueness by strong induction on `card`.
- The predicate is not vacuous: the ← direction of Theorem 1 exhibits a witness.
- At `⊥` there are no options, so `g ⊥ = 0` is forced.

### 1.11 `IsPPosition (t : ℕ) (μ : YoungDiagram) : Prop` (impredicative least closed pair)

```
∀ P N : YoungDiagram → Prop,
  (∀ κ, (∀ ν, IsMove t κ ν → N ν) → P κ) →        -- (A) all moves land in N ⇒ κ ∈ P
  (∀ κ ν, IsMove t κ ν → P ν → N κ) →             -- (B) some move lands in P ⇒ κ ∈ N
  P μ
```

Literal reading: `μ` lies in the `P`-component of **every** pair of predicates `(P, N)` closed under rules (A) and (B). In other words, `μ` is in the `P`-part of the least such pair (the inductive mutual definition of P/N-positions, encoded impredicatively in `Prop`).

Adversarial checks:

- **Not trivially true.** Take `(P₀, N₀)` to be the genuine normal-play P- and N-positions. They satisfy (A) and (B), so `IsPPosition t μ → P₀ μ`.
- **Not trivially false.**
  - Conversely, if `P₀ μ`, then for any closed `(P, N)`, strong induction on `card` gives `P₀ κ → P κ` and `N₀ κ → N κ`, using (A) and (B) respectively. This needs well-foundedness (1.5), which holds.
  - Hence `IsPPosition t = P₀`, the standard normal-play P-positions (the player who just moved wins).
- **No disjointness or totality requirement on `(P, N)`.** None is needed: the least closed pair is automatically disjoint and, for a well-founded game, total.
  - The bare encoding with `P = N = fun _ => True` satisfies both rules, but it cannot make `IsPPosition` trivially true, because the definition quantifies over *all* closed pairs.
  - Empirical confirmation (`sanity_check.out`): I computed the least fixed point literally (iterating the rules from `(∅, ∅)`) for t ∈ {0, 1, 2, 3, 4, 5, 6, 8} over |μ| ≤ 14. Its `P` equals `{μ : SG(μ) = 0}`, and `P`, `N` partition the universe, in every case.
- `⊥` (no moves) satisfies `IsPPosition t ⊥` for every `t`, through rule (A) applied vacuously.
- **Universe.** `P N : YoungDiagram → Prop` quantifies over `Prop`-valued predicates, so the whole definition lives in `Prop`. That is impredicative and legitimate in Lean's `Prop`; there is no universe trap.

## 2. Theorems (all 3)

### 2.1 `isSpragueGrundyFunction_iff_eq_grundyFormula`

Statement SHA-256 `ee6ea763db90af272d4c6b6ba563cd394a433ec359415252172ac0869d45606a` (recomputed, matches).

```
∀ (t : ℕ), 2 ≤ t → Even t → ∀ (g : YoungDiagram → ℕ),
  IsSpragueGrundyFunction t g ↔ g = grundyFormula t
```

- **Quantifiers.** Universal over `t`, then over `g : YoungDiagram → ℕ` (all functions). `g = grundyFormula t` is equality of functions (funext).
- **Hypotheses.** `2 ≤ t` and `Even t`, so `t ∈ {2, 4, 6, …}`.
- **Conclusion.** The ↔ carries both directions:
  - (←) `grundyFormula t` satisfies the mex equation at every diagram, so it *is* a Sprague–Grundy function.
  - (→) every Sprague–Grundy function equals it, which is uniqueness.
  - Together these say exactly: "the Sprague–Grundy function of the game (rim-hook removal with lengths in `{odd ≤ t+1} ∪ {t}`) is `μ ↦ (|μ| mod 2) + 2·(#{c ∈ μ : t ∣ h(c)} mod 2)`". This is the strongest natural form. It is neither vacuous nor only one-directional.
- **Edge cases.**
  - Empty diagram: the formula gives `0 % 2 + 2·(0 % 2) = 0`, which matches the forced `g ⊥ = 0`.
  - `t = 2`: allowed lengths are {1, 2, 3}. Brute force over |μ| ≤ 14 gives 0 mismatches.
  - Large `t` (`t > |μ|`): `tWeight = 0` and only odd lengths ≤ |μ| are relevant, so the formula reduces to `|μ| mod 2`.
  - Value range: {0, 1, 2, 3}, and all four values occur. At `t = 2`: `⊥` → 0, `[1]` → 1, `[2]` → 2, and `[3]` → 3 (hooks 3, 2, 1; weight 1; |μ| = 3). The brute-force SG value agrees in each case (§1.8).
- **Hypothesis necessity.**
  - Odd `t` is genuinely excluded: brute force finds counterexamples at t = 3 (`[3]`, `[2,1]`, `[1,1,1]`, …) and at t = 5 and t = 1.
  - `t = 0` (which is even) is excluded by `2 ≤ t`. For `t = 0` the game is single-cell removal and `tWeight 0 = 0`, so the identity would also hold there. The hypothesis is therefore a harmless restriction rather than a hidden necessity.
- **Brute force.** 0 mismatches for t ∈ {2, 4, 6, 8} over all 508 diagrams with |μ| ≤ 14. This is evidence, not proof; the kernel proof is what counts.

### 2.2 `isPPosition_iff`

Statement SHA-256 `c9df7cfe654b5df6f623e053fb11ff7d564ea98c5310c24929c6015001943269` (recomputed, matches).

```
∀ (t : ℕ), 2 ≤ t → Even t → ∀ (μ : YoungDiagram),
  IsPPosition t μ ↔ (Even μ.card ∧ Even (tWeight t μ))
```

- **Parsing.** `↔` (precedence 20) is looser than `∧` (precedence 35), so the right-hand side is the conjunction.
- **Reading.** For even `t ≥ 2`, `μ` is a normal-play P-position (per the least-closed-pair definition 1.11) iff `|μ|` and the number of cells with hook length divisible by `t` are both even.
- **Relation to Theorem 1.** This is consistent with, but stated independently of, Theorem 1: P-position ⇔ SG value 0 ⇔ `grundyFormula = 0` ⇔ both parities even.
  - It uses `Even` directly rather than `% 2`, so the flagged modulo footgun cannot touch it.
  - It is a theorem about the *game* (via 1.11), not about `IsSpragueGrundyFunction`. A defect in one of the two encodings would therefore not silently carry over to the other.
- **Edge cases.**
  - `⊥`: P-position, and `Even 0 ∧ Even 0` holds.
  - `[1]`: N-position (one move to `⊥`), and `|μ| = 1` is odd.
  - `[2,2]` at `t = 2`: P-position, with |μ| = 4 and tWeight = 2. This case is reproduced in the example.
- **Brute force.** The least fixed point `P` matches the right-hand side with 0 mismatches for t ∈ {2, 4, 6, 8}, |μ| ≤ 14. There are mismatches at t = 3 (56) and t = 5 (80), so `Even t` is not decorative here either.

### 2.3 `example_two_two`

Statement SHA-256 `76beaf20f5289c44345dcdf600a01245a5ba2f02a9da93da787643d35dc484fc` (recomputed, matches).

```
∀ (μ ν₁ ν₂ : YoungDiagram),
  μ.rowLens = [2, 2] → ν₁.rowLens = [2, 1] → ν₂.rowLens = [2] →
    hookLength μ (0,0) = 3 ∧ hookLength μ (0,1) = 2 ∧ hookLength μ (1,0) = 2 ∧ hookLength μ (1,1) = 1 ∧
    μ.card = 4 ∧ tWeight 2 μ = 2 ∧ IsPPosition 2 μ ∧
    IsMove 2 μ ν₁ ∧ IsMove 2 μ ν₂ ∧
    ∀ (g : YoungDiagram → ℕ), IsSpragueGrundyFunction 2 g → (g μ = 0 ∧ g ν₁ = 1 ∧ g ν₂ = 2)
```

- **Parsing.**
  - `∀ g` extends to the end of the term.
  - `→` is looser than `∧`, so the final clause is `∀ g, (IsSG 2 g → (g μ = 0 ∧ g ν₁ = 1 ∧ g ν₂ = 2))`.
  - The whole conclusion is a right-nested 10-way conjunction.
- **Hypotheses.** All three are satisfiable: `[2,2]`, `[2,1]` and `[2]` are valid row-length lists. Each determines its diagram uniquely: `μ = {(0,0),(0,1),(1,0),(1,1)}`, `ν₁ = μ \ {(1,1)}`, `ν₂ = {(0,0),(0,1)}`. The statement is therefore a concrete instance, not a vacuous one.
- **Content, checked literally.**
  - Hook lengths are 3, 2, 2, 1, in the 0-based (row, col) convention.
  - `μ.card = 4`.
  - `tWeight 2 μ = 2`, from the hooks 2 and 2.
  - `μ` is a P-position.
  - `μ → ν₁` removes the single cell `(1,1)`, a length-1 move.
  - `μ → ν₂` removes row 1, a horizontal domino of length 2. It is legal **only through the `h = t` disjunct** of 1.4, so the example exercises that disjunct.
  - Full option list from `[2,2]` at t = 2: `[1]` (length 3), `[1,1]` (2), `[2]` (2), `[2,1]` (1). The length-4 removal is blocked by `NoTwoByTwo`. The option `g`-values are {1, 2, 2, 1}, whose mex is 0.
- **The `g` clause.**
  - It is conditional on `IsSpragueGrundyFunction 2 g`. In isolation that would be vacuous if no such `g` existed. Theorem 2.1 (←) at `t = 2` supplies one, so the clause has content.
  - It asserts specific values 0, 1, 2, which agree with `grundyFormula 2` on `μ`, `ν₁` and `ν₂`.
- **Pins on library semantics.**
  - `hookLength μ (0,0) = 3` pins 0-based coordinates.
  - `μ.card = 4` on `[2,2]` excludes readings of `card` as row count, column count or first-row length (each would give 2). It is consistent with the number of cells. See O1.

## 3. Flagged footgun: `modulo_operator` (`HMod.hMod` at `Nat`) in `grundyFormula`

**Assessment: benign. No fidelity defect.**

1. **Divisor.** It is the literal `2`, never a variable, so the ℕ convention `n % 0 = n` cannot be triggered.
2. **No sign issues.** ℕ has none, so the `Int.emod`/`Int.fmod`/`tmod` distinctions are irrelevant. `n % 2 ∈ {0, 1}` with `n % 2 = 0 ↔ Even n`.
3. **Parenthesization is the intended one.** The printed term keeps `2 * (tWeight t μ % 2)`. A misparse `2 * tWeight t μ % 2` would mean `(2 * tWeight) % 2 = 0` and would erase the high bit. The pretty-printer would have shown no parentheses in that case.
4. **Scope.** The formula's two `% 2` uses produce exactly the binary digits `(|μ| mod 2, w mod 2)`, so the value range is {0, 1, 2, 3}. `grundyFormula` appears only in Theorem 2.1. Theorem 2.2 restates the zero set with `Even`, so it is independent of `%`. The example checks the formula's values on three concrete diagrams, and the brute-force model reproduces Theorem 2.1 exactly.
5. **The other "mod-like" operation is `∣`.** It appears in `tWeight` with `t ≥ 2` by hypothesis, so the `0 ∣ n` edge case is unreachable in the theorems.

## 4. Other trap checklist (requested items)

| Trap | Status |
|---|---|
| ℕ truncating subtraction | **Absent.** No `-` anywhere. Length is `card (μ \ ν)`, never `μ.card − ν.card`. |
| `% 2` / `HMod.hMod` | Benign (§3). |
| 0-based vs 1-based | 0-based (Mathlib). Pinned by `hookLength μ (0,0) = 3`. Transpose invariance (§0) makes row/column swaps harmless. |
| `Finset.sdiff` | Correct skew-shape difference. Nonempty because `ν < μ`. |
| `induce` + `Connected` on empty set | `Connected` needs `Nonempty`, so an empty set is not connected. Unreachable anyway because of `ν < μ`. |
| `NoTwoByTwo` | Correct, with no boundary underflow. Excludes the length-4 "removal" of `[2,2]`. |
| `YoungDiagram` conventions | Lower sets in ℕ × ℕ. `<` is strict cell inclusion. `rowLens` is injective. |
| Impredicative `IsPPosition` | Equals the standard normal-play P-positions, by well-foundedness. Neither vacuous nor trivial (§1.11). |
| Vacuous or trivial predicates | None found. `IsMove` is inhabited (example). `IsSpragueGrundyFunction` is inhabited (2.1 ←). `IsPPosition` is true at `[2,2]` and false at `[1]`. |
| Rim-hook definition vs classical | Literal predicate ↔ hook-length bijection on all 508 diagrams with |μ| ≤ 14. |
| Hypotheses of theorems | `Even t` is necessary (counterexamples for odd t). `2 ≤ t` only excludes `t = 0`, where the claim would also hold. |

## 5. Open items for Phase 2 (not defects found in the packet's terms)

- **O1. `YoungDiagram.card` is used but not included in the packet.** It occurs in `grundyFormula`, in `isPPosition_iff` and in the example. I read it as `μ.cells.card` (the number of boxes).
  - The example pins `card [2,2] = 4`.
  - Theorem 2.1, given the true Sprague–Grundy values (brute force), pins its **parity** to `|μ| mod 2`.
  - Neither pins it literally. Phase 2 should confirm its body: either the Mathlib definition or, if `Challenge` defines it outside the namespace, a packet-completeness gap.
- **O2. The move set includes the even length `h = t`** besides the odd lengths `≤ t + 1`. Phase 2 should confirm this matches the informal rules. The namespace's "odd-length" wording alone would not suggest it, and the theorems fail without it (§1.4).
- **O3. `t` range.** The statements cover all even `t ≥ 2` and say nothing about odd `t` or `t = 0`. If the informal claim covers a different range of `t`, that is a scope difference to record.

## 6. Bottom line of this blind reading

Read literally, the three kernel statements say the following. For every even `t ≥ 2`, consider the normal-play game on Young diagrams where a move deletes one rim hook (a nonempty, edge-connected, 2 × 2-free skew strip) whose length is odd and at most `t+1`, or exactly `t`. Then:

1. Its Sprague–Grundy function exists, is unique, and equals `(|μ| mod 2) + 2·(#{cells with hook length divisible by t} mod 2)`.
2. Its P-positions are exactly the diagrams for which both of those parities are even.
3. The worked instance `[2,2]` at `t = 2` (hooks 3, 2, 2, 1, weight 2, P-position, legal moves to `[2,1]` and `[2]` with Grundy values 0, 1, 2) holds.

I found no encoding trap. The flagged modulo footgun is benign. My literal Python model of every definition agrees with all three statements for |μ| ≤ 14 and t ∈ {2, 4, 6, 8}. The open items are O1 (the body of `card` is outside the packet), O2 (confirm the `h = t` move against the informal rules) and O3 (the range of `t`).
