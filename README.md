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

- **Joseph Kahane and Aviezri S. Fraenkel**, *"k-Welter—a generalization of Welter's game"* (`doi:10.1016/0097-3165(87)90073-2`) — Full text read. Section 4, Theorem 3 (p. 6) solves bounded-jump k-Welter games for k = 2^m - 1; at t = 2 (k = 3) this coincides with the move set S_2 = {1, 2, 3}. For even t >= 4 the move sets S_t differ.
- **Yuki Irie**, *"p-Saturations of Welter's game and the irreducible representations of symmetric groups"* (`doi:10.1007/s10801-017-0799-6`) — Full text read. Relates base-p digits of Welter's game and p-saturations to hook-length divisibility counts on Young diagrams.
- **Aaron N. Siegel**, *"Combinatorial Game Theory"* (`doi:10.1090/gsm/146`) — Chapter IV, Section 1 (Theorems IV.1.2-IV.1.3) gives the Sprague-Grundy mex characterization and normal-play P/N-position rules.
- **Gordon James and Adalbert Kerber**, *"The Representation Theory of the Symmetric Group"* (Encyclopedia of Mathematics and its Applications 16, Addison-Wesley (1981)) — Section 2.7 (Lemma 2.7.13 and Statement 2.7.40) develops the abacus bead-slide correspondence for rim hooks and t-weight, proved directly from grid definitions in Bridge.lean.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
