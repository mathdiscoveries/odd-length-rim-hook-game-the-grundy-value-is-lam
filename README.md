# Grundy values in the odd-length rim-hook game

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
- **Yuki Irie**, *"p-Saturations of Welter's game and the irreducible representations of symmetric groups"* (`doi:10.1007/s10801-017-0799-6`, `arXiv:1604.07214`) — Full text read. Relates base-p digits of Welter's game and p-saturations to hook-length divisibility counts on Young diagrams.
- **Aaron N. Siegel**, *"Combinatorial Game Theory"* (`doi:10.1090/gsm/146`) — Chapter IV, Section 1 (Theorems IV.1.2-IV.1.3) gives the Sprague-Grundy mex characterization and normal-play P/N-position rules.
- **Gordon James and Adalbert Kerber**, *"The Representation Theory of the Symmetric Group"* (Encyclopedia of Mathematics and its Applications 16, Addison-Wesley (1981); Cambridge reissue `doi:10.1017/CBO9781107340732`) — Section 2.7 develops the abacus and the t-weight, and our proof uses this method. Lemma 2.7.13 matches the removal of a rim hook of length h with lowering a beta-number by h to a free place. isBeadMove_of_isRimHookRemoval and exists_isRimHookRemoval_of_bead (Bridge.lean) adapt it to rim hooks defined by grid connectivity: each removal is a bead move of the same length, and each bead move down into a gap comes from a removal. Statement 2.7.40 equates the number of rim t-hooks removed down to the t-core with the number of hook lengths divisible by t. We take the second number as w_t. tWeight_eq_wt (Bridge.lean) proves that it equals the number of bead-gap pairs at distance divisible by t, and wt_move_t (Abacus.lean) that a bead move of length t >= 1 lowers that number by one.
- **R. Sprague**, *"Über zwei Abarten von Nim"* (`Zbl 0017.14602`) — Sprague (1937) treats four distinct heap sizes in Section 1 and credits Kowalewski with the variant.
- **C. P. Welter**, *"The theory of a class of games on a sequence of squares, in terms of the advancing operation in a special group"* (`doi:10.1016/S1385-7258(54)50028-4`) — Bibliographic record only. The unrestricted coin rule was checked in Kahane and Fraenkel (1987), Section 2.
- **N. Duvdevani and A. S. Fraenkel**, *"Properties of k-Welter's game"* (`doi:10.1016/0012-365X(89)90320-8`) — For three coins, Theorem 3 gives a winning strategy for every positive bound. At bound 3 this is our game at t = 2 on diagrams with at most three rows, so isPPosition_iff (Corollary 2) independently proves which of these positions are second-player wins. Theorem 5 computes values for three coins and bounds of the form 2^m − 2 with m ≥ 2. These bounds do not include 3, and our theorems do not cover them.
- **Nhan Bao Ho**, *"The game Max-Welter"* (`arXiv:1202.4075`) — Abstract only. Max-Welter restricts play to the rightmost coin.
- **Yuki Irie**, *"A base-p Sprague–Grundy type theorem for p-calm subtraction games: Welter's game and representations of generalized symmetric groups"* (`arXiv:1912.12573`) — Theorems 3.9 and 3.13 concern p-saturations of disjunctive sums, including sums of Welter’s games. They do not impose the length set S_t.
- **Tomoaki Abuku and Masato Tada**, *"Multiple Hook Removing Game Whose Starting Position is a Rectangular Young Diagram with the Unimodal Numbering"* (`arXiv:2112.12963`) — Abstract only. The multiple hook game starts from a rectangular diagram with unimodal numbering.
- **Yuki Motegi**, *"Game positions of Multiple Hook Removing Game"* (`arXiv:2112.14200`) — Abstract only. Motegi characterizes positions of the multiple hook game.
- **Shenxing Zhang**, *"On the linearity of the periods of subtraction games"* (`doi:10.1016/j.tcs.2023.114350`) — Example 2.4 and Proposition 2.5(4) together give the Grundy values of one heap for the moves {1, t, t + 1} at every even t >= 2. At t = 2 this set is S_2 and the heap game is our game on diagrams with at most one row, so isSpragueGrundyFunction_iff_eq_grundyFormula (Theorem 1) independently proves these values, which are Example 2.4(2) with c = 3. For even t >= 4 the set is smaller than S_t and the games differ, although the values of a heap of n equal those that Theorem 1 gives for a row of n cells. The proof of Theorem 1.4(1) in Section 5 gives the values for the odd moves up to t - 1 together with t, a set without t + 1 that our theorems do not cover. The numbers are those of the author's version of July 30, 2025. The companion paper cites this work beside its proposition on single rows, which is not formalized in this package.

## Provenance and Review Status

Generated and checked by AI systems. Local Lean 4 kernel build, axiom-check (`OddLengthRimHookGameTheGrundyValueIsLam/Verify.lean`, 88 public theorems and lemmas), and local specification-comparison results (14 entries: 3 compared theorems and 11 definitions) are recorded in `OddLengthRimHookGameTheGrundyValueIsLam/receipt.json`. An earlier version of this package was registered in the Palomar Registry; independent external mechanical re-checking by Palomar Comparator and automated editorial review of this updated revision take place in the Palomar submission pipeline upon re-submission (no external Palomar Comparator execution receipt covering this revision is pinned in this repository). No human mathematician has yet refereed the proof.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
