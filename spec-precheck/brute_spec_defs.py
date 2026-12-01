"""Brute-force check of the Spec definitions (skew-shape rim hooks)."""
# Standard Library
import sys
from functools import lru_cache


def parts(n, m=None):
    if m is None:
        m = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for p in parts(n - k, k):
            yield (k,) + p


def cells(p):
    return frozenset((i, j) for i, r in enumerate(p) for j in range(r))


def connected(s):
    s = set(s)
    if not s:
        return False
    st = [next(iter(s))]
    seen = {st[0]}
    while st:
        i, j = st.pop()
        for d in ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)):
            if d in s and d not in seen:
                seen.add(d)
                st.append(d)
    return seen == s


def no_square(s):
    return not any((i, j + 1) in s and (i + 1, j) in s and (i + 1, j + 1) in s
                   for (i, j) in s)


def hook(c, s):
    i, j = c
    return (sum(1 for d in s if d[0] == i and d[1] >= j) +
            sum(1 for d in s if d[1] == j and d[0] > i))


def subparts(p):
    # all partitions nu contained in p
    def rec(k, cap):
        if k == len(p):
            yield ()
            return
        for r in range(min(p[k], cap), -1, -1):
            for rest in rec(k + 1, r):
                yield (r,) + rest
    for q in rec(0, p[0] if p else 0):
        yield tuple(x for x in q if x)


def main(tmax, nmax):
    bad = 0
    for t in range(2, tmax + 1, 2):
        allowed = lambda h: (h % 2 == 1 and h <= t + 1) or h == t

        @lru_cache(None)
        def g(p):
            cp = cells(p)
            opts = set()
            for q in subparts(p):
                if q == p:
                    continue
                d = cp - cells(q)
                if no_square(d) and connected(d) and allowed(len(d)):
                    opts.add(g(q))
            m = 0
            while m in opts:
                m += 1
            return m
        for n in range(nmax + 1):
            for p in parts(n):
                cp = cells(p)
                w = sum(1 for c in cp if hook(c, cp) % t == 0)
                f = n % 2 + 2 * (w % 2)
                if g(p) != f:
                    bad += 1
                    print('MISMATCH t=%d p=%s g=%d f=%d' % (t, p, g(p), f))
        print('t=%d checked |lam|<=%d' % (t, nmax))
    return bad


if __name__ == '__main__':
    sys.exit(1 if main(int(sys.argv[1]), int(sys.argv[2])) else 0)
