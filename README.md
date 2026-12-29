# Odd-length rim-hook game: the Grundy value is |λ| mod 2 plus twice the parity of the t-weight

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/odd-length-rim-hook-game-the-grundy-value-is-lam
- **Repository:** https://github.com/mathdiscoveries/odd-length-rim-hook-game-the-grundy-value-is-lam
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Joseph Kahane and Aviezri S. Fraenkel**, *"k-Welter—a generalization of Welter's game"* (`doi:10.1016/0097-3165(87)90073-2`) — Full text read. Section 4, Theorem 3 (p. 6) solves bounded-jump k-Welter games for k = 2^m - 1; at t = 2 (k = 3) this coincides with the move set S_2 = {1, 2, 3}, so isSpragueGrundyFunction_iff_eq_grundyFormula (Theorem 1) and isPPosition_iff (Corollary 2) independently prove the t = 2 special case. For even t >= 4 the move sets S_t differ.
- **Yuki Irie**, *"p-Saturations of Welter's game and the irreducible representations of symmetric groups"* (`doi:10.1007/s10801-017-0799-6`) — Full text read. Relates base-p digits of Welter's game and p-saturations to hook-length divisibility counts on Young diagrams.
- **Aaron N. Siegel**, *"Combinatorial Game Theory"* (`doi:10.1090/gsm/146`) — Chapter IV, Section 1 (Theorems IV.1.2-IV.1.3) gives the Sprague-Grundy mex characterization and normal-play P/N-position rules.
- **Gordon James and Adalbert Kerber**, *"The Representation Theory of the Symmetric Group"* (Encyclopedia of Mathematics and its Applications 16, Addison-Wesley (1981)) — Section 2.7 (Lemma 2.7.13 and Statement 2.7.40) develops the abacus bead-slide correspondence for rim hooks and t-weight, proved directly from grid definitions in Bridge.lean.

## Provenance and Review Status

Generated and checked by AI systems. Local Lean 4 kernel build, axiom-check (`OddLengthRimHookGameTheGrundyValueIsLam/Verify.lean`, 88 public theorems and lemmas), and local specification-comparison results (14 entries: 3 compared theorems and 11 definitions) are recorded in `OddLengthRimHookGameTheGrundyValueIsLam/receipt.json`. An earlier version of this package was registered in the Palomar Registry; independent external mechanical re-checking by Palomar Comparator and automated editorial review of this updated revision take place in the Palomar submission pipeline upon re-submission (no external Palomar Comparator execution receipt covering this revision is pinned in this repository). No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
