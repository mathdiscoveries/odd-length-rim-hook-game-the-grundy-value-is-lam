"""Exact brute force of the rim-hook game, straight from its definition.

A position is a partition, a weakly decreasing tuple of positive parts. A
move removes a rim hook: a sub-diagram nu < lam whose skew shape lam/nu is
edge-connected and holds no 2 x 2 square of cells. Moves are generated from
that grid definition (connectivity by flood fill, the square test cell by
cell), never from the bead model the proof uses, so the replay checks the
proof's reduction instead of assuming it. Integers only.

Imported by compute.py and by the figure scripts; it prints nothing and
sets the replay bound SIZE_CAP used in the paper. The result counts are
computed.
"""

# Standard Library
from functools import lru_cache

SIZE_CAP = 14  # partitions up to this size are cheap to enumerate


def partitions(n, most=None):
    """Every partition of n with parts at most `most`, as tuples."""
    assert n >= 0
    most = n if most is None else most
    if n == 0:
        return [()]
    out = []
    for first in range(min(n, most), 0, -1):
        out.extend((first, ) + rest for rest in partitions(n - first, first))
    return out


def partitions_upto(bound):
    """Every partition of size at most `bound`, smallest size first."""
    assert isinstance(bound, int) and 0 <= bound <= SIZE_CAP, bound
    return [lam for n in range(bound + 1) for lam in partitions(n)]


def cells(lam):
    return {(i, j) for i, row in enumerate(lam) for j in range(row)}


def subdiagrams(lam):
    """Every partition nu contained in lam (nu_i <= lam_i), lam included."""

    def grow(i, cap):
        if i == len(lam):
            return [()]
        out = [()]  # every later part zero
        for part in range(1, min(lam[i], cap) + 1):
            out.extend((part, ) + rest for rest in grow(i + 1, part))
        return out

    return grow(0, lam[0] if lam else 0)


def connected(shape):
    """Edge-connectivity of a nonempty finite cell set (flood fill)."""
    start = next(iter(shape))
    seen, todo = {start}, [start]
    while todo:
        i, j = todo.pop()
        for cell in ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)):
            if cell in shape and cell not in seen:
                seen.add(cell)
                todo.append(cell)
    return len(seen) == len(shape)


def has_square(shape):
    return any((i + 1, j) in shape and (i, j + 1) in shape
               and (i + 1, j + 1) in shape for i, j in shape)


@lru_cache(maxsize=None)
def removals(lam):
    """(nu, h) for every rim-hook removal lam -> nu; h counts its cells."""
    big = cells(lam)
    out = []
    for nu in subdiagrams(lam):
        shape = big - cells(nu)
        if shape and connected(shape) and not has_square(shape):
            out.append((nu, len(shape)))
    return tuple(out)


def allowed(t, h):
    """The move lengths S_t: odd and at most t + 1, or exactly t."""
    return (h % 2 == 1 and h <= t + 1) or h == t


def moves(t, lam):
    return [nu for nu, h in removals(lam) if allowed(t, h)]


def hooks(lam):
    """Hook lengths row by row: arm + leg + the cell itself."""
    cols = [sum(row > j for row in lam) for j in range(lam[0])] if lam else []
    return [lam[i] - j + cols[j] - i - 1
            for i in range(len(lam)) for j in range(lam[i])]


def weight(t, lam):
    """w_t: the number of cells whose hook length t divides."""
    return sum(h % t == 0 for h in hooks(lam))


def formula(t, lam):
    """(|lam| mod 2) + 2 (w_t mod 2)."""
    return sum(lam) % 2 + 2 * (weight(t, lam) % 2)


def mex(values):
    out = 0
    while out in values:
        out += 1
    return out


def grundy(t, bound):
    """Sprague-Grundy values of every partition of size <= bound."""
    out = {}
    for lam in partitions_upto(bound):
        out[lam] = mex({out[nu] for nu in moves(t, lam)})
    return out


def losing(t, bound):
    """P-positions by the normal-play rule, independently of grundy()."""
    out = {}
    for lam in partitions_upto(bound):
        out[lam] = all(not out[nu] for nu in moves(t, lam))
    return out


@lru_cache(maxsize=None)
def replay(t, bound):
    """Exact replay at (t, bound): counts and the formula's mismatches."""
    assert isinstance(t, int) and t >= 1, t
    values, lose = grundy(t, bound), losing(t, bound)
    counts = [sum(v == k for v in values.values()) for k in range(4)]
    return {
        'positions': len(values),
        'moves': sum(len(moves(t, lam)) for lam in values),
        'counts': counts,
        'top': max(values.values()),
        'grundy_mismatches': sum(values[lam] != formula(t, lam)
                                 for lam in values),
        'p_mismatches': sum(lose[lam] != (values[lam] == 0)
                            for lam in values),
    }
