"""Checks for vacancy-tree.md and vacancy-switches.md. Uses labelled occurrences."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb
from random import Random
from check_original_walks import rank, basis

rng = Random(7265403)
stats = Counter()


def columns(values, m, r, restored):
    # A column matroid is the rank-r truncation of a binary matroid
    # restricted to the restored tokens plus a free matroid on the rest.
    E = frozenset(range(m * r))

    def independent(C, A):
        if len(A) > r:
            return False
        W = [values[C][x] for x in A if x in restored]
        return rank(W) == len(W)

    def closure(C, A):
        assert independent(C, A)
        return A | frozenset(x for x in E - A if not independent(C, A | {x}))

    return independent, closure


def missing(grid, m, r):
    return [set(range(m)) - {x // r for x in col} for col in grid]


def verify(grid, ind, E, r, vacant=None, hand=None):
    all_tokens = frozenset().union(*grid)
    assert all_tokens == E - ({hand} if hand is not None else set())
    assert sum(map(len, grid)) == len(all_tokens)
    for C, A in enumerate(grid):
        assert len(A) == r - (vacant == C)
        assert len(A) == len({x // r for x in A}) and ind(C, A)


def tree(grid, m, r, ind, closure, D=(), audit=False, k=None):
    # Continue the search after the first augmentation when auditing
    # returns. The returned augmentation is always a single actual path.
    E = frozenset(range(m * r))
    origin = {x: C for C, A in enumerate(grid) for x in A}
    (hand,) = E - set(origin)
    (X,) = [C for C, A in enumerate(grid) if len(A) < r]
    verify(grid, ind, E, r, X, hand)
    G = missing(grid, m, r)
    i0 = hand // r
    assert all(i0 in G[C] for C in D)
    reached = set()
    nodes = [(X, grid, (X,), ())]
    nodes_by_col = [[] for C in grid]
    best = None
    for B, state, path, moved in nodes:
        cur_missing = set(range(m)) - {x // r for x in state[B]}
        if audit:
            verify(state, ind, E, r, B, hand)
        K = closure(B, state[B])
        nodes_by_col[B].append((K, cur_missing, path, moved))
        stats["nodes"] += 1
        stats["return_nodes"] += int(B in path[:-1])
        if B in D:
            assert i0 in cur_missing
        if i0 in cur_missing and hand not in K and best is None:
            out = state.copy()
            out[B] = out[B] | {hand}
            verify(out, ind, E, r)
            best = out
            stats["augmentations"] += 1
            stats["longest_augmentation"] = max(
                stats["longest_augmentation"], len(path)
            )
            stats["return_augmentations"] += int(len(path) != len(set(path)))
            if not audit:
                return best
        candidates = list(origin.keys())
        rng.shuffle(candidates)
        for x in candidates:
            if x in reached or x in K or x // r not in cur_missing:
                continue
            if B in D and x // r == i0:
                continue
            C = origin[x]
            assert C != B and x in state[C]
            nxt = state.copy()
            nxt[B] = state[B] | {x}
            nxt[C] = state[C] - {x}
            reached.add(x)
            nodes.append((C, nxt, path + (C,), moved + (x,)))
    if not audit:
        assert best is None
    a = [sum(x // r == i for x in reached) for i in range(m)]
    b = [len(L) for L in nodes_by_col]
    assert sum(b) == sum(a) + 1
    exc = [set() for _ in grid]
    for C, L in enumerate(nodes_by_col):
        F = E
        remaining = grid[C]
        exceptions = set()
        for z, (K, miss, path, moved) in enumerate(L, 1):
            if moved:
                x = moved[-1]
                assert x in F and x not in K
                remaining = remaining - {x}
            assert K & F != F
            F = F & K
            assert len(remaining) == r - z and F == closure(C, remaining)
            exceptions |= G[C] - miss
            assert len(exceptions) <= z - 1
            stats["prefix_intersections"] += 1
            if k is not None and z > k:
                assert F == remaining
        stats["exceptional_pairs"] += len(exceptions)
        for i in exceptions:
            exc[i].add(C)
        if C in D:
            exceptions = exceptions | {i0}
        for i in G[C] - exceptions:
            T = set(range(i * r, (i + 1) * r)) - reached
            if best is not None:
                T.discard(hand)
            assert T <= F
            assert len(T) <= r - b[C]
            stats["rank_comparisons"] += 1
    for i in range(m):
        assert len(exc[i]) <= a[i]
    if best is None:
        stats["stalled"] += 1
        for h in range(1, r + 1):
            I = {i for i in range(m) if a[i] < h}
            J = {C for C in range(m) if b[C] >= h}
            if len(I) + len(J) > m:
                assert all(
                    C in exc[i] or (i == i0 and C in D) for C in J for i in I & G[C]
                )
                if not D:
                    assert (
                        len(I) <= 2 * r - 1 and len(J) <= r + h - 1 and m <= 4 * r - 3
                    )
                stats["cuts"] += 1
                break
        else:
            assert False
    stats["completed_trees"] += 1
    return best


def cyclic(m, r):
    return [frozenset(((C - j) % m) * r + j for j in range(r)) for C in range(m)]


def construct(m, r, mode):
    E = frozenset(range(m * r))
    values = []
    for C in range(m):
        if C and mode == 0:
            values.append(values[0])
        elif mode == 1:
            values.append(
                sum([rng.sample([1 << j for j in range(r)], r) for i in range(m)], [])
            )
        else:
            values.append(sum([basis(r, rng) for i in range(m)], []))
    grid = cyclic(m, r)
    order = rng.sample(sorted(E), m * r)
    S = set()
    for x in order:
        S.add(x)
        ind, cl = columns(values, m, r, S)
        C = next(C for C, A in enumerate(grid) if x in A)
        if ind(C, grid[C]):
            continue
        grid[C] = grid[C] - {x}
        grid = tree(grid, m, r, ind, cl)
        if grid is None:
            assert m < 4 * r - 2
            return
    verify(grid, ind, E, r)
    stats["constructed"] += 1
    stats["guaranteed"] += int(m >= 4 * r - 2)


def planted(m, r):
    grid = cyclic(m, r)
    hand = rng.randrange(m * r)
    X = next(C for C, A in enumerate(grid) if hand in A)
    grid[X] = grid[X] - {hand}
    values = []
    for C in range(m):
        row_values = [0] * (m * r)
        B = basis(r, rng)
        for x, v in zip(sorted(grid[C]), B):
            row_values[x] = v
        for i in range(m):
            inc = list(range(i * r, (i + 1) * r))
            v = next((x for x in inc if row_values[x]), None)
            if v is not None:
                inc.remove(v)
                if C == X and hand in inc:
                    inc.remove(hand)
                    inc.insert(0, hand)
                inc.insert(0, v)
            picked = []
            for x in inc:
                if not row_values[x]:
                    while True:
                        z = rng.randrange(1, 1 << r)
                        if rank(picked + [z]) > len(picked):
                            row_values[x] = z
                            break
                picked.append(row_values[x])
            assert rank(picked) == r
        values.append(row_values)
    E = frozenset(range(m * r))
    ind, cl = columns(values, m, r, E)
    tree(grid, m, r, ind, cl, audit=True)
    D = [C for C, S in enumerate(missing(grid, m, r)) if hand // r in S]
    if len(D) >= 2:
        tree(grid, m, r, ind, cl, rng.sample(D, 2), True)


def check_switches(m, r):
    # Uniform matroid. Exhaustive row incidence patterns with fixed
    # short column 0 and short row 0. Each pattern has the same number
    # of label assignments. Check all cuts and both switch counts.
    s = m - r
    V = set(range(m))
    N = [list(combinations(range(m), s + (C == 0))) for C in range(m)]
    graphs = []
    for G in product(*N):
        deg = Counter(i for col in G for i in col)
        if all(deg[i] == s + (i == 0) for i in V):
            graphs.append(tuple(map(set, G)))
    assert graphs
    for p in range(1, m + 1):
        for I in map(set, combinations(range(m), p)):
            for J in map(set, combinations(range(m), m + 1 - p)):
                up = Counter()
                down = Counter()
                for G in graphs:
                    w = sum(len(G[C] & I) for C in J)
                    wp = sum(len(G[D] - I) for D in V - J)
                    assert wp == w - s + 1 - (0 in I) - (0 in J)
                    nup = ndown = 0
                    for C in J - {0}:
                        for D in V - J - {0}:
                            a = G[D] - G[C]
                            b = G[C] - G[D]
                            nup += len(I & a) * len(b - I)
                            ndown += len(I & b) * len(a - I)
                    assert ndown <= w * wp
                    up[w] += nup
                    down[w - 1] += ndown
                    stats["switch_states"] += 1
                assert up == down
                stats["switch_cuts"] += 1


def test():
    for r in range(2, 7):
        for m in sorted(set([r, r + 1, r + 2, 2 * r, 4 * r - 2, 4 * r + 1])):
            for mode in range(3):
                for _ in range(6):
                    construct(m, r, mode)
        for m in (r, r + 1, r + 2, 2 * r):
            for _ in range(40):
                planted(m, r)
    # All binary labellings of the rank-two row vectors for two
    # columns. They give both solvable and obstructed square cases.
    for W in product(list(permutations((1, 2, 3), 2)), repeat=4):
        V = [W[0] + W[1], W[2] + W[3]]
        grid = cyclic(2, 2)
        grid[0] = grid[0] - {0}
        ind, cl = columns(V, 2, 2, set(range(4)))
        if ind(1, grid[1]):
            tree(grid, 2, 2, ind, cl, audit=True, k=1)
    for m, r in [(3, 2), (4, 2), (4, 3), (5, 4)]:
        check_switches(m, r)
    for k in range(1, 2501):
        s = 1024 * k
        assert s - 1 > 30 * s / 32
        assert (s / 2 - 1) ** 2 - 2 * k * (s + 1) >= s * s / 8
        assert 16 * k / 3 > 4 * k + 1
        stats["constant_checks"] += 1
    print(dict(stats))


if __name__ == "__main__":
    test()
