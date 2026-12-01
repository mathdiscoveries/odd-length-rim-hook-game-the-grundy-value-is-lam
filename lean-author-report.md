# Lean author report (Stage S3b): odd-length rim-hook game

Pod `odd-length-rim-hook-game-the-grundy-value-is-lam`, target
`OddLengthRimHookGameTheGrundyValueIsLam`. Run 2026-11-27 (UTC 08:2x–08:3x).
Generated and checked by AI systems.

## Result

**3 of 3 Spec theorems are proved in the Lean kernel. No claim is left
outside it.**

| Spec theorem | Proof location | Axioms (`#print axioms`) |
| --- | --- | --- |
| `isSpragueGrundyFunction_iff_eq_grundyFormula` | `Basic.lean:268` | `propext`, `Classical.choice`, `Quot.sound` |
| `isPPosition_iff` | `Basic.lean:345` | `propext`, `Classical.choice`, `Quot.sound` |
| `example_two_two` | `Basic.lean:420` | `propext`, `Classical.choice`, `Quot.sound` |

`Verify.lean` also exports the three Box 1 example equalities
(`hookLength_two_two_corner`, `tWeight_two_two_two`,
`grundyFormula_two_two_two`), which use the same three axioms. That is 6
declarations in total. The captured output is in
`.runs/seats/lean-author/verify-axioms.txt`, whose SHA-256 is
`411b7f8b…cf762`. That digest equals the receipt's `axioms_stdout_sha256`.

## What was done in this run

The proof files (`Defs`, `Bead`, `Bridge`, `Abacus`, `Basic`, `Sanity`,
`Verify` and the root module) were already complete when this seat started,
with zero `sorry`. This run made no change to any `.lean` file. It re-ran
the gate on the current files and recorded the receipts:

1. The brief's exact gate command
   (`ourotrix check-lean -d … -t OddLengthRimHookGameTheGrundyValueIsLam -o …/receipt.json`)
   returned **exit 0, status PASS** in 5 m 28 s. The log is
   `.runs/seats/lean-author/check-lean.log`.
2. That plain run replaced an earlier receipt that had been made in
   strict-fidelity mode (`fidelity_mode: true`, `audit: audit.md ok`). The
   new receipt had `fidelity_mode: false` and `audit: null`. To keep the
   receipt as strong as before, the gate was re-run with `-f -a
   <lean/OddLengthRimHookGameTheGrundyValueIsLam>` added. It returned
   **exit 0, status PASS** in 5 m 20 s. The log is
   `.runs/seats/lean-author/check-lean-strict.log`. That receipt is the one
   on disk now, at `lean/OddLengthRimHookGameTheGrundyValueIsLam/receipt.json`
   (SHA-256 `7e732f45…2fb763`). It matches the earlier strict receipt in
   every field except `source_doc`, which is now an absolute path instead
   of `theoretician/report.md`. Copies of the earlier strict receipt and the
   plain receipt are kept as `.runs/seats/lean-author/receipt.prev.json` and
   `receipt.plain.json`.

## Gate receipt (strict run)

- `status: PASS`, `mode: full_kernel_build`, `kernel_bound: true`,
  `allow_native_decide: false`.
- Spec comparator: 14 declarations checked, 0 mismatches. These are the 3
  theorem types and the 11 reachable Spec definitions. The Trusted
  Definition Surface has 12 entries: the 11 `Defs` definitions and one
  auxiliary proof term, `isMove_two_two_two_one._proof_1`.
- Fidelity: `3 of 3 claims exact in Lean`, strict, with the blind audit
  `audit.md` passing.
- Sanity (`Sanity.lean`): 3 named non-vacuity witnesses, 20 affirmative and
  18 negative definition tests, zero `sorry`. Every Sanity theorem uses only
  axioms from {`propext`, `Classical.choice`, `Quot.sound`} (several use
  fewer, or none).
- Footguns: one kernel flag, `modulo_operator` on `grundyFormula`. Both
  remainders are `% 2`, which is the intended parity. `audit.md` signs this
  off.
- Bridges: `SpecBlind.lean` does not exist, so `SpecEquiv.lean` has no
  obligations (`bridges: 0`). None was written.

## Pure-kernel hygiene

A grep over all 9 `.lean` files found no `sorry`, `admit`, `axiom`
declaration, `native_decide`, `set_option`, `macro`, `syntax`, `elab`,
`run_cmd`, `#eval`, `import Lean`, `partial`, `opaque`, `unsafe`,
`implemented_by` or `@[extern]`. The only hits were the frozen `sorry`
placeholders in `Spec.lean`, which serve as specification statements, and
one comment line in `Sanity.lean`. `lakefile.toml` sets
`autoImplicit = false` and `relaxedAutoImplicit = false`. `Spec.lean` has
SHA-256 `00d5498b…5caa`, matching `spec_sha256` in `fidelity.json`, so the
frozen specification is unmodified. `Sanity.lean` likewise matches its
recorded `sanity_sha256` (`289da6e3…298e`).

## Proof architecture (for downstream readers)

- `Bridge.lean` encodes a Young diagram as a finite bead set (`beta N μ`).
  Hook lengths become bead–gap distances, and rim-hook removals of length
  `h` become moves of a bead `h` places down into a gap.
- `Bead.lean` and `Abacus.lean` work on the `t`-abacus. A move of length `t`
  lowers the `t`-weight by exactly one. They also prove the existence of an
  odd move that preserves the parity of `w` (Lemma P) and of one that flips
  it (Lemma F).
- `Basic.lean` shows that every move changes the formula `f` and that every
  smaller value is reachable, so `f` satisfies the mex recursion. Uniqueness
  follows by strong induction on `|μ|`, and the P-positions are exactly the
  zeros of `f`. The worked example reduces to `decide` on
  `YoungDiagram.ofRowLens` after the main theorem fixes `g`.

## Barriers

None. No proved claim is left outside the Lean kernel.

## Judgment calls

- I re-ran the gate with `-f -a` in addition to the brief's plain command,
  so that the receipt on disk keeps the strict-fidelity and audit fields the
  earlier receipt had. Both runs exited 0. To override this, re-run the
  plain command, and the plain receipt will replace the strict one.
- I left `source_doc` as the absolute path the tool wrote, rather than
  spending another 5-minute gate run to recover the earlier relative form.
- I made no edits to the proof files, because they were complete and
  passing. The pod is not a git repository, so nothing was committed.
