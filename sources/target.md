# Odd-length rim-hook game: the value law and the second-player wins

This file states the mathematics that the package proves. The written proof is in
[report.md](report.md), and [claims.md](claims.md) names the Lean theorem for each claim.

## Definitions

- A **partition** `lam` is a Young diagram: a finite set of cells `(i, j)`, row `i` and column `j`
  numbered from `0`, that contains `(i', j')` whenever it contains `(i, j)` and `i' <= i`, `j' <= j`.
  The empty diagram is included. `|lam|` is the number of cells.
- Two cells are **adjacent** if they share an edge.
- `nu` is obtained from `lam` by **removing a rim hook** if `nu` is a diagram properly contained in
  `lam` and the set of removed cells `lam / nu` is connected under adjacency and contains no `2 × 2`
  square. The **length** of the rim hook is its number of cells.
- For a natural number `t`, the **allowed lengths** are `S_t = {h : h odd and h <= t + 1} ∪ {t}`. A
  **move** `lam -> nu` removes a rim hook whose length lies in `S_t`. Two players move alternately,
  and a player who cannot move loses (normal play).
- The **hook length** of a cell `(i, j)` of `lam` is the number of cells of `lam` in row `i` at
  columns `>= j` plus the number of cells of `lam` in column `j` at rows `> i`. The **t-weight**
  `w_t(lam)` is the number of cells of `lam` whose hook length is divisible by `t`.
- `mex s`, for a set `s` of natural numbers, is the number `m` that is not in `s` while every
  natural number below `m` is in `s`.
- A function `g` from partitions to `ℕ` is a **Sprague–Grundy function** at `t` if
  `g(lam) = mex { g(nu) : lam -> nu a move }` for every partition `lam`.
- The **P-positions** and **N-positions** form the least pair of sets of partitions closed under two
  rules: a partition all of whose moves lead to N is in P, and a partition with some move to P is in
  N. So a partition without moves is a P-position, and P-positions are those that the player to move
  loses.

## Statements

**Theorem 1.** Let `t >= 2` be even. A function `g` from partitions to `ℕ` satisfies
`g(lam) = mex { g(nu) : lam -> nu a move }` for every partition `lam` if and only if
`g(lam) = (|lam| mod 2) + 2 (w_t(lam) mod 2)` for every partition `lam`. In particular the
Sprague–Grundy function exists, is unique, equals this formula, and takes values in `{0, 1, 2, 3}`.

**Corollary 2.** Let `t >= 2` be even. A partition `lam` is a P-position if and only if `|lam|` is
even and `w_t(lam)` is even.

**Example 3** (Proposition 3 in the paper). Let `t = 2`, so `S_2 = {1, 2, 3}`. The partition `(2, 2)`
has hook lengths `3, 2, 2, 1` at the cells `(0, 0), (0, 1), (1, 0), (1, 1)`, so `|(2, 2)| = 4` and
`w_2((2, 2)) = 2`. It is a P-position, `(2, 1)` and `(2)` are options of it, and every Sprague–Grundy
function `g` at `t = 2` has `g((2, 2)) = 0`, `g((2, 1)) = 1` and `g((2)) = 2`.

## Range

Theorem 1 and Corollary 2 are stated for even `t >= 2` only. At `t = 3` the row `(3)` has
Sprague–Grundy value `1`, while the formula gives `3`.
