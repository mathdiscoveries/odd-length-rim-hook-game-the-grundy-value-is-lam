# Lean formalization notes: odd-length rim-hook game

Target `OddLengthRimHookGameTheGrundyValueIsLam` (`odd-length-rim-hook-game-the-grundy-value-is-lam`).
Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Result

**3 of 3 compared theorems are proved unconditionally in pure-kernel Lean 4. No claim is left
outside the Lean kernel.**

| Compared theorem | Proof location | Axioms (`#print axioms`) |
| --- | --- | --- |
| `isSpragueGrundyFunction_iff_eq_grundyFormula` | `Basic.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `isPPosition_iff` | `Basic.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `example_two_two` | `Basic.lean` | `propext`, `Classical.choice`, `Quot.sound` |

`Verify.lean` prints axioms for every public theorem across the import closure of
`OddLengthRimHookGameTheGrundyValueIsLam` (88 declarations in total, including the 3 compared
theorems, the 3 worked-example equalities `hookLength_two_two_corner`, `tWeight_two_two_two`,
`grundyFormula_two_two_two`, and all supporting public library theorems), each using only axioms
from `{propext, Classical.choice, Quot.sound}`. `Sanity.lean` is checked separately as a standalone
target and is not imported by `Verify.lean`.

## Verification summary

- **Kernel build and axiom check:** full pure-kernel Lean 4 build with `allow_native_decide: false`;
  `lakefile.toml` sets `autoImplicit = false` and `relaxedAutoImplicit = false`.
- **Local specification comparison:** local comparison recorded in `OddLengthRimHookGameTheGrundyValueIsLam/receipt.json` checks `Challenge.lean` against `Solution.lean` across 14 entries (all 3 compared theorems in `comparator.json` plus 11 definitions), with 0 mismatches; external Palomar Comparator re-verification of this updated revision is pending in the Palomar submission pipeline.
- **Sanity checks (`Sanity.lean`):** 3 named non-vacuity witnesses plus affirmative and negative
  definition tests, zero `sorry`, standard axioms only.
- **Statement fidelity:** all 3 of 3 compared claims match the companion paper (recorded in
  `OddLengthRimHookGameTheGrundyValueIsLam/fidelity.json`). The single modulo operator flag on
  `grundyFormula` uses `% 2` on natural-number counts, which is the intended parity encoding.

## Pure-kernel hygiene

All proof modules (`Defs.lean`, `Bead.lean`, `Bridge.lean`, `Abacus.lean`, `Basic.lean`,
`Sanity.lean`, `Verify.lean`, `Solution.lean`, and the root module) contain zero `sorry`, `admit`,
custom `axiom`, `native_decide`, metaprogramming (`macro`, `syntax`, `elab`, `run_cmd`, `#eval`,
`import Lean`), `partial`, `opaque`, `unsafe`, `implemented_by`, or `@[extern]`. The only `sorry`
placeholders are the 3 intentional specification statements in `Challenge.lean`.

## Proof architecture

- `Bridge.lean` encodes a Young diagram as a finite bead set (`beta N μ`). Hook lengths become
  bead-gap distances, and rim-hook removals of length `h` become moves of a bead `h` places down
  into a gap.
- `Bead.lean` and `Abacus.lean` work on the `t`-abacus. A move of length `t` lowers the `t`-weight
  by exactly one. They also prove the existence of an odd move that preserves the parity of `w`
  (Lemma P) and of one that flips it (Lemma F).
- `Basic.lean` shows that every move changes the formula `f` and that every smaller value is
  reachable, so `f` satisfies the mex recursion. Uniqueness follows by strong induction on `|μ|`,
  and the P-positions are exactly the zeros of `f`. The worked example reduces to `decide` on
  `YoungDiagram.ofRowLens` after the main theorem fixes `g`.

## Barriers

None. No proved claim is left outside the Lean kernel.
