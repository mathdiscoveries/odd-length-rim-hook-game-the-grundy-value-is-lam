"""Hermetic exact computation script for odd-length rim-hook game (Draft 7).

Runs isolated inside the hermetic compute sandbox with rimhook.py declared in
[compute] inputs, verifying every numeric table entry, worked example,
odd-parameter discrepancy, and move-deletion check from the grid definition.
"""

from __future__ import annotations

import rimhook
from ouropen_emit import Emitter


def restricted_values(allowed_set: set[int], bound: int) -> dict[tuple[int, ...], int]:
    """Compute Grundy values via mex recursion over restricted rim-hook lengths."""
    values: dict[tuple[int, ...], int] = {}
    for mu in rimhook.partitions_upto(bound):
        opts = {values[nu] for nu, h in rimhook.removals(mu) if h in allowed_set}
        values[mu] = rimhook.mex(opts)
    return values


def subtraction_values(allowed_set: set[int], stop: int) -> list[int]:
    """Compute single-row subtraction Grundy values below length `stop`."""
    vals: list[int] = []
    for n in range(stop):
        vals.append(rimhook.mex({vals[n - h] for h in allowed_set if h <= n}))
    return vals


def conjugate(lam: tuple[int, ...]) -> tuple[int, ...]:
    """Conjugate partition of `lam`."""
    if not lam:
        return ()
    return tuple(sum(r > j for r in lam) for j in range(max(lam)))


def count_partitions_upto_dp(bound: int) -> int:
    """Count total integer partitions of size <= `bound` via DP."""
    dp = [1] + [0] * bound
    for k in range(1, bound + 1):
        for s in range(k, bound + 1):
            dp[s] += dp[s - k]
    return sum(dp)


def lengths_for(t: int) -> list[int]:
    """Allowed move lengths in S_t up to t + 1."""
    return [h for h in range(1, t + 2) if rimhook.allowed(t, h)]


def main() -> None:
    e = Emitter()

    # 1. Main grid replay through |lam| <= 14 for even t in {2, 4, 6, 8, 10}
    replay_bound = rimhook.SIZE_CAP
    all_parts = rimhook.partitions_upto(replay_bound)
    partition_count = len(all_parts)
    e.check('dp_matches_enum_14', partition_count == count_partitions_upto_dp(replay_bound))

    even_ts = [2, 4, 6, 8, 10]
    replay_rows: list[str] = []
    attained_vals: set[int] = set()
    for t in even_ts:
        rep = rimhook.replay(t, replay_bound)
        e.check(f'replay_exact_t{t}', rep['grundy_mismatches'] == 0 and rep['p_mismatches'] == 0)
        e.check(f'replay_pos_t{t}', rep['positions'] == partition_count)
        gmap = rimhook.grundy(t, replay_bound)
        attained_vals.update(gmap.values())
        c0, c1, c2, c3 = rep['counts']
        replay_rows.append(
            f'$t={t}$ & ${rep["moves"]}$ & ${c0}$ & ${c1}$ & ${c2}$ & ${c3}$ \\\\'
        )
    e.check('attained_all_four', sorted(attained_vals) == [0, 1, 2, 3])
    e.emit('replay_bound', replay_bound, note='Maximum partition size replayed in Table 1')
    e.emit('partition_count', partition_count, note='Total partitions of size <= 14')
    e.emit_table('replay_rows', '\n'.join(replay_rows))

    # 2. Hero banner: t = 4, lambda = (3, 2)
    hero_t = even_ts[1]
    hero_lam = (3, 2)
    hero_hooks = rimhook.hooks(hero_lam)
    hero_size = sum(hero_lam)
    hero_wt = rimhook.weight(hero_t, hero_lam)
    hero_opts = sorted(rimhook.moves(hero_t, hero_lam), key=lambda nu: (-sum(nu), nu))
    hero_gmap = rimhook.grundy(hero_t, hero_size)
    hero_opt_vals = sorted({hero_gmap[nu] for nu in hero_opts})
    hero_mex = rimhook.mex(set(hero_opt_vals))
    e.check('hero_mex_matches_formula', hero_mex == rimhook.formula(hero_t, hero_lam) == hero_gmap[hero_lam])
    e.check('hero_opt_vals_012', hero_opt_vals == [0, 1, 2])
    e.emit('hero_t', hero_t, note='Banner parameter t = 4')
    e.emit('hero_r0', hero_lam[0], note='First part of hero partition (3, 2)')
    e.emit('hero_r1', hero_lam[1], note='Second part of hero partition (3, 2)')
    e.emit('hero_size', hero_size, note='Number of cells of (3, 2)')
    e.emit('hero_wt', hero_wt, note='4-weight of (3, 2)')
    e.emit('hero_mex', hero_mex, note='Grundy value of (3, 2) at t = 4')
    e.emit('hero_opt_count', len(hero_opts), note='Number of legal options from (3, 2) at t = 4')

    # 3. Worked example Proposition 3 (t = 2, (2, 2)) & Python box check
    ex_t = even_ts[0]
    ex_lam = (2, 2)
    ex_opts = sorted(rimhook.moves(ex_t, ex_lam))
    ex_expected_opts = [(1,), (1, 1), (2,), (2, 1)]
    e.check('example_opts_match', ex_opts == ex_expected_opts)
    ex_gmap = rimhook.grundy(ex_t, sum(ex_lam))
    def G(lam, t):  # value law, Theorem 1
        col = [sum(r > j for r in lam)
               for j in range(max(lam, default=0))]
        w = sum((r - j + col[j] - i - 1) % t == 0
                for i, r in enumerate(lam) for j in range(r))
        return sum(lam) % 2 + 2 * (w % 2)
    opts = [[2, 1], [2], [1, 1], [1]]  # moves from (2,2) at t=2
    assert {G(m, 2) for m in opts} == {1, 2}
    assert G([2, 2], 2) == 0 and G([], 2) == 0
    for nu in ex_opts + [ex_lam, ()]:
        e.check(f'box_g_matches_{len(nu)}_{sum(nu)}', G(list(nu), ex_t) == ex_gmap[nu])
    ex_hooks_22 = rimhook.hooks(ex_lam)
    ex_hooks_21 = rimhook.hooks((2, 1))
    ex_hooks_2 = rimhook.hooks((2,))
    e.check('ex_hooks_22', ex_hooks_22 == [3, 2, 2, 1])
    e.check('ex_hooks_21', ex_hooks_21 == [3, 1, 1])
    e.check('ex_hooks_2', ex_hooks_2 == [2, 1])
    e.emit('ex_size', sum(ex_lam), note='Size of (2, 2)')
    e.emit('ex_w2', rimhook.weight(ex_t, ex_lam), note='2-weight of (2, 2)')
    e.emit('ex_h00', ex_hooks_22[0], note='Corner hook length of (2, 2)')
    e.emit('ex_h01', ex_hooks_22[1], note='Hook length (0, 1) of (2, 2)')
    e.emit('ex_h10', ex_hooks_22[2], note='Hook length (1, 0) of (2, 2)')
    e.emit('ex_h11', ex_hooks_22[3], note='Hook length (1, 1) of (2, 2)')
    e.emit('ex_g21', ex_gmap[(2, 1)], note='Grundy value of (2, 1) at t = 2')
    e.emit('ex_g2', ex_gmap[(2,)], note='Grundy value of (2) at t = 2')
    e.emit('ex_g22', ex_gmap[ex_lam], note='Grundy value of (2, 2) at t = 2')
    e.emit('ex_L_cells', sum(ex_lam) - sum((1,)), note='Cells removed by L-strip (2, 2) -> (1)')

    # 4. Setup examples: S_4 = {1, 3, 4, 5} and row (4) chain
    s4 = lengths_for(4)
    e.check('s4_set', s4 == [1, 3, 4, 5])
    row4 = (4,)
    row4_hooks = rimhook.hooks(row4)
    row4_w2 = rimhook.weight(2, row4)
    row4_doms = [nu for nu, h in rimhook.removals(row4) if h == 2]
    e.check('row4_props', row4_hooks == [4, 3, 2, 1] and row4_w2 == 2 and len(row4_doms) == 1)
    e.emit('s4_len3', s4[1], note='Second element of S_4')
    e.emit('s4_len4', s4[2], note='Third element of S_4 (even t = 4)')
    e.emit('s4_len5', s4[3], note='Maximal length t + 1 in S_4')
    e.emit('row4_n', row4[0], note='Size of row (4)')
    e.emit('row4_w2', row4_w2, note='2-weight of row (4)')

    # 5. Value map Figure 2 check (t = 4, cell n = 4, w = 1)
    vmap_t = even_ts[1]
    vmap_ex_n = even_ts[1]
    vmap_ex_w = len(hero_lam) - 1
    gmap_4 = rimhook.grundy(vmap_t, replay_bound)
    cell_4_1 = [lam for lam in all_parts if sum(lam) == vmap_ex_n and rimhook.weight(vmap_t, lam) == vmap_ex_w]
    cell_4_1_vals = {gmap_4[lam] for lam in cell_4_1}
    e.check('vmap_cell_4_1', len(cell_4_1) == 4 and cell_4_1_vals == {2})
    e.emit('vmap_t', vmap_t, note='Parameter t = 4 in Figure 2')
    e.emit('vmap_ex_n', vmap_ex_n, note='Column coordinate |lam| = 4 in Figure 2 example')
    e.emit('vmap_ex_w', vmap_ex_w, note='Row coordinate w_4 = 1 in Figure 2 example')
    e.emit('vmap_4_1_val', next(iter(cell_4_1_vals)), note='Shared Grundy value at |lam|=4, w_4=1')
    e.emit('vmap_4_1_cnt', len(cell_4_1), note='Number of partitions at |lam|=4, w_4=1')

    # 6. Odd t counterexample & replay (odd t <= 13 through |lam| <= 14)
    odd_ts = list(range(1, replay_bound, 2))
    odd_top = max(odd_ts)
    for t in odd_ts:
        og = rimhook.grundy(t, replay_bound)
        e.check(f'odd_t{t}_size_parity', all(v == sum(lam) % 2 for lam, v in og.items()))
    t3_lam = (3,)
    g3_3 = rimhook.grundy(3, 3)[t3_lam]
    f3_3 = rimhook.formula(3, t3_lam)
    e.check('odd3_disagrees', g3_3 == 1 and f3_3 == 3)
    e.emit('odd_top', odd_top, note='Largest odd parameter verified through |lam| <= 14')
    e.emit('odd3_t', len(t3_lam) * 3, note='Odd parameter t = 3')
    e.emit('odd3_g', g3_3, note='Exact Grundy value of (3) at t = 3')
    e.emit('odd3_f', f3_3, note='Formula f_3((3)) discrepancy')

    # 7. Move deletions & Proposition 15 row-deletion subtraction checks
    # (a) t = 4 dropping 3 -> {1, 4, 5}, witness (3, 3) of size 6
    del4_allowed = set(lengths_for(4)) - {3}
    del4_vals = restricted_values(del4_allowed, 6)
    del4_bad = [mu for mu in del4_vals if del4_vals[mu] != rimhook.formula(4, mu)]
    e.check('del4_witness', min(sum(mu) for mu in del4_bad) == 6 and (3, 3) in del4_bad and (2, 2, 2) in del4_bad)
    e.emit('del4_drop', 1 + 2, note='Deleted interior odd length 3 at t = 4')
    e.emit('del4_smallest', min(sum(mu) for mu in del4_bad), note='Smallest failing size for t=4 without length 3')
    e.emit('del4_opt_2', del4_vals[(2,)], note='Option (2) value under t=4 minus {3}')
    e.emit('del4_opt_32', del4_vals[(3, 2)], note='Option (3,2) value under t=4 minus {3}')
    e.emit('del4_val', del4_vals[(3, 3)], note='Restricted Grundy value of (3, 3) at t=4 minus {3}')
    e.emit('del4_f', rimhook.formula(4, (3, 3)), note='Formula f_4((3, 3))')

    # (b) Survivals through size 14 and t=8 without 9 breaking at row (15)
    t6_no3 = restricted_values(set(lengths_for(6)) - {3}, replay_bound)
    e.check('t6_no3_thru14', all(t6_no3[mu] == rimhook.formula(6, mu) for mu in t6_no3))
    for d_len in (3, 5, 7, 9):
        t8_no_d = restricted_values(set(lengths_for(8)) - {d_len}, replay_bound)
        e.check(f't8_no{d_len}_thru14', all(t8_no_d[mu] == rimhook.formula(8, mu) for mu in t8_no_d))
    del8_row15_sub = subtraction_values(set(lengths_for(8)) - {9}, 16)[15]
    del8_row15_f = rimhook.formula(8, (15,))
    e.check('del8_row15_breaks', del8_row15_sub == 0 and del8_row15_f == 3)
    e.emit('del8_drop', 1 + 8, note='Dropped length t+1 = 9 at t = 8')
    e.emit('del8_row_n', len(subtraction_values(set(lengths_for(8)) - {9}, 16)) - 1, note='Least failing row length 2*8 - 1 = 15')
    e.emit('del8_row_val', del8_row15_sub, note='Deleted-game value at row (15) for t = 8')
    e.emit('del8_row_f', del8_row15_f, note='Original f_8((15)) value')

    # (c) Proposition 15 full period & subset check across t in {2, 4, 6, 8, 10}
    for t in even_ts:
        full = lengths_for(t)
        period = 2 * t - 1
        allowed_del = set(full) - {t + 1}
        sub = subtraction_values(allowed_del, period + max(allowed_del))
        for n, val in enumerate(sub):
            res = n % period
            pred = res % 2 + (2 if res >= t else 0)
            e.check(f'prop15_t{t}_n{n}', val == pred)
        first_diff = next(n for n, val in enumerate(sub) if val != rimhook.formula(t, (n,) if n else ()))
        e.check(f'prop15_first_diff_t{t}', first_diff == period)
        stop = 2 * t + max(full)
        orig = [rimhook.formula(t, (n,) if n else ()) for n in range(stop)]
        for mask in range(1 << len(full)):
            kept = {h for bit, h in enumerate(full) if mask & (1 << bit)}
            e.check(f'prop15_mask_{t}_{mask}', (subtraction_values(kept, stop) == orig) == ({1, t, t + 1} <= kept))

    e.save()


if __name__ == '__main__':
    main()
