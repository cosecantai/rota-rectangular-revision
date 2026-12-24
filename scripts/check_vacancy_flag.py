"""Rank-chain tests for vacancy-flag.md. All weights use rational arithmetic."""

from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, chain
from random import Random
from check_original_walks import rank, basis

rng = Random(4439305)
stats = Counter()
E8 = frozenset(range(8))
holes = frozenset(
    frozenset([2 * i, 2 * i + 1, 2 * j, 2 * j + 1])
    for i, j in combinations(range(4), 2)
    if (i, j) != (2, 3)
)


@lru_cache(None)
def vr(S):
    return min(4, len(S)) - int(S in holes)


def allsets(E):
    return [frozenset(T) for t in range(len(E) + 1) for T in combinations(E, t)]


sub = allsets(E8)
vbases = [T for T in sub if len(T) == vr(T) == 4]


def proof(U, W, flags, r, R, full=True):
    m = len(U)
    a = r - 1
    t = [R(X) for X in U]
    s = [R(X) for X in W]
    covers = [[R(X | Y) == R(Y) for Y in W] for X in U]
    for k, G in enumerate(flags):
        assert len(G) == r - s[k]
        # A step is (independent set for upper, independent set for lower,
        # actual witness set). Use their closures implicitly.
        for high, low, Y in G:
            assert R(high) == R(low) + 1 == R(high | low)
            assert R(low | Y) == R(Y) < R(high | Y)
            assert sum(R(X | Y) > R(Y) for X in U) <= a
        if G:
            assert R(G[0][0]) == r and R(G[-1][1] | W[k]) == s[k]
            for L, H in zip(G, G[1:]):
                assert R(L[1] | H[0]) == R(L[1]) == R(H[0])
        valid = all(x <= s[k] or sum(C) >= a for x, C in zip(t, covers))
        if full:
            assert valid

        def data(X):
            P = frozenset(
                idx for idx, (h, l, Y) in enumerate(G) if R(h | X) == R(l | X)
            )
            assert len(P) == R(W[k] | X) - s[k]
            x = max(0, R(X) - s[k])
            assert x <= len(P)
            w = Fraction(x, len(P)) if x else Fraction(0)
            stats["fractional"] += 0 < w < 1
            return P, w

        I = [data(X) for X in U]
        J = [data(X) for X in W]
        for i, C in enumerate(covers):
            for j, c in enumerate(C):
                if c:
                    assert I[i][0] <= J[j][0] and I[i][1] <= J[j][1]
        for p in range(len(G)):
            A = [w for P, w in I if p in P]
            B = [w for P, w in J if p in P]
            assert len(A) <= a
            if valid:
                assert sum(A) <= sum(B)
                stats["weighted_pivots"] += 1
                stats["positive_pivots"] += sum(A) > 0
        if valid:
            assert sum(max(0, x - s[k]) for x in t) <= sum(max(0, x - s[k]) for x in s)
            stats["comparisons"] += 1
    if full:
        assert sum(t) <= sum(s)


def synthetic():
    # Test nonzero fractional scores with synthetic chains. Keep all
    # positive rows within the allowed exceptional budget for each witness.
    for _ in range(1300):
        m = 8
        U = [rng.choice(sub) for i in range(3)] + [frozenset() for i in range(m - 3)]
        W = [rng.choice(vbases) for j in range(3)] + [
            rng.choice(sub) for j in range(m - 3)
        ]
        flags = []
        for X in W:
            K = set(X)
            G = []
            for x in rng.sample(sorted(E8), 8):
                if vr(frozenset(K | {x})) > vr(frozenset(K)):
                    G.append((frozenset(K | {x}), frozenset(K), frozenset(K)))
                    K.add(x)
            flags.append(G[::-1])
        proof(U, W, flags, 4, vr)
        stats["synthetic"] += 1


def augment(g, v, r, R, check):
    m = len(g)
    E = frozenset(range(m * r))
    rows = [frozenset(range(i * r, (i + 1) * r)) for i in range(m)]
    home = {x: j for j, C in enumerate(g) for x in C}
    hand = E - home.keys()

    def verify(Q):
        assert all(R(C) == len(C) == len({x // r for x in C}) for C in Q)
        assert len(frozenset.union(*Q)) == sum(map(len, Q))

    verify(g)
    assert hand
    path = [(j, g, ()) for j, C in enumerate(g) if len(C) < r]
    rng.shuffle(path)
    labels = {}
    cand = rng.sample(sorted(E), len(E))
    flags = [[] for j in g]
    W = g.copy()
    if check:
        for j, C in enumerate(g):
            K = C
            for x in rows[0]:
                if R(K | {x}) > R(K):
                    flags[j].append((K | {x}, K, K))
                    K = K | {x}
            flags[j].reverse()
    ans = None
    usable = set()
    for j, Q, vis in path:
        stats["visits"] += 1
        stats["returns"] += j in vis
        if check:
            verify(Q)
        used = {x // r for x in Q[j]}
        for x in cand:
            if x in labels or x // r in used or R(Q[j] | {x}) == len(Q[j]):
                continue
            P = Q.copy()
            P[j] = Q[j] | {x}
            if x in hand:
                usable.add(x)
                if ans is None:
                    ans = P
                    verify(P)
                    if not check:
                        return ans
                continue
            h = home[x]
            assert x in P[h] and h != j
            P[h] = P[h] - {x}
            labels[x] = j
            if check:
                flags[h].append((W[h], W[h] - {x}, P[h]))
            W[h] = W[h] - {x}
            path.append((h, P, vis + (j,)))
    if check:
        U = [C - frozenset(labels) - usable for C in rows]
        assert sum(map(len, U)) == sum(map(len, W)) + len(hand - usable)
        proof(U, W, flags, r, R, m >= 3 * r - 3)
        stats["forests"] += 1
    if ans is None:
        assert m < 3 * r - 3
        stats["stalled"] += 1
    return ans


def test():
    for S in sub:
        for T in sub:
            assert vr(S) + vr(T) >= vr(S | T) + vr(S & T)
            if S <= T:
                assert vr(S) <= vr(T) <= vr(S) + len(T - S)
            stats["rank_axioms"] += 1
    synthetic()
    for r in range(2, 7):
        for m in sorted({r, r + 1, 2 * r - 1, 3 * r - 4, 3 * r - 3, 3 * r - 2}):
            for rep in range(15 if r != 4 else 30):
                vamos = r == 4 and rep >= 10
                v = sum(
                    [
                        (
                            rng.sample(sorted(rng.choice(vbases)), r)
                            if vamos
                            else (
                                basis(r, rng)
                                if rep % 2
                                else rng.sample([1 << i for i in range(r)], r)
                            )
                        )
                        for _ in range(m)
                    ],
                    [],
                )

                @lru_cache(60000)
                def R(A):
                    return (
                        vr(frozenset(v[x] for x in A))
                        if vamos
                        else rank(v[x] for x in A)
                    )

                g = [frozenset() for _ in range(m)]
                check = {rng.randrange(m * r), m * r - 1}
                for z in range(m * r):
                    g = augment(g, v, r, R, z in check)
                    if g is None:
                        break
                if g is not None:
                    assert all(len(C) == R(C) == r for C in g)
                    stats["solutions"] += 1
                    stats["guaranteed"] += m >= 3 * r - 3
                    stats["vamos"] += vamos
                    stats["vamos_guaranteed"] += vamos and m >= 3 * r - 3
    print(dict(stats))


if __name__ == "__main__":
    test()
