"""Standalone exact-rational verification script for Paper 2:
'Local multipliers and sums of products: Signed cancellation on every open set'.

Verifies with zero floating-point arithmetic (Python standard library only:
int, Fraction, itertools, math, hashlib):
  1. Small examples (Examples 1-3, zero-mass obstruction, A^2 separate-basis rank 9,
     and m = 1, 2 moment-curve pure-residual identities);
  2. All 9 truncated Boolean Koszul rank table entries (Section 5), 6 Grigoriev
     Nullstellensatz designs, 3 perturbed distinct-point pools with explicit ordered
     fiber cancellation, plus empty-block and single-block boundary cases;
  3. Torus moment-vanishing rules, nonzero corner values, and counts for n = 3, 4, 5
     (Section 8);
  4. Non-affine negative control (rank 18/18) and order-10 sign identity check across
     all 92,378 row-count vectors;
  5. Complete generation and independent integer-scale replay of the 3,276-triple
     rational weight table on 28 normalized 3x3 permanent products (Section 9:
     10,206 exact zero-residual fiber coordinates and 19,656 ordered non-polynomial
     local multiplier tests).

Usage:
  python -I -B -S verify_paper2_tables.py
"""
import ast
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations as choose, combinations_with_replacement, permutations, product
from math import comb, lcm, prod
import sys


def ast_zero_float_guard():
    """Verify statically that this script uses zero floats, complex literals, or int/int true-divisions."""
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise AssertionError(f"Forbidden literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id in ("float", "complex", "Decimal"):
            raise AssertionError(f"Forbidden type {node.id} at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                raise AssertionError(f"Forbidden negative power at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if (isinstance(node.left, ast.Constant) and isinstance(node.left.value, int)
                    and isinstance(node.right, ast.Constant) and isinstance(node.right.value, int)):
                raise AssertionError(f"Forbidden int/int division at line {node.lineno}")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def columns(vectors, goal=None):
    """Sparse column elimination. Retain leftmost independent columns and back-substitute."""
    basis = {}
    history = []

    def reduce_vector(vec):
        v = {i: Q(x) for i, x in vec.items() if x}
        steps = {}
        while v and (pivot := min(v)) in basis:
            c = v[pivot]
            steps[pivot] = c
            for i, x in basis[pivot].items():
                new = v.get(i, 0) - c * x
                if new:
                    v[i] = new
                else:
                    v.pop(i, None)
        return v, steps

    for name, vec in vectors:
        v, used = reduce_vector(vec)
        if v:
            i = min(v)
            lead = v[i]
            basis[i] = {k: x / lead for k, x in v.items()}
            if goal is not None:
                history.append((i, name, lead, used, vec))
                if len(basis) == len(goal):
                    break
    if goal is None:
        return len(basis)
    require(len(history) == len(goal), "deficient correction rank")
    rest, known = reduce_vector(dict(enumerate(goal)))
    require(not rest, "inconsistent correction")
    answer = {}
    check = [Q(0)] * len(goal)
    for i, name, lead, used, original in reversed(history):
        a = answer[name] = known.get(i, 0) / lead
        for k, x in original.items():
            check[k] += a * x
        for k, x in used.items():
            known[k] = known.get(k, 0) - a * x
    require(check == goal, "correction residual")
    return answer


def rank(vecs):
    return columns(enumerate(vecs))


def dot(u, v):
    return sum((x * y for x, y in zip(u, v, strict=True) if x and y), Q(0))


def check_small_examples():
    # Example 1: one summand (1, 2) with weights (2, -1)
    require(2 + (-1) == 1 and 2 * 1 + (-1) * 2 == 0, "example 1")
    # Example 2: two summands checkerboard and zero-mass scalar obstruction
    r_mat = [[a + b for b in (3, 4)] for a in (1, 2)]
    mu_mat = [[15, -12], [-12, 10]]
    had = [[mu_mat[i][j] * r_mat[i][j] for j in range(2)] for i in range(2)]
    require(r_mat == [[4, 5], [5, 6]] and sum(map(sum, mu_mat)) == 1, "example 2 mass")
    require(had == [[60, -60], [-60, 60]], "example 2 checkerboard")
    require(all(sum(row) == 0 for row in had) and all(sum(col) == 0 for col in zip(*had)),
            "example 2 marginals")
    r_bad = [[a + b - 3 for b in (0, 2)] for a in (0, 4)]
    require(r_bad == [[-3, -1], [1, 3]], "zero-mass residual")
    require(sum(Q((-1) ** (i + j), r_bad[i][j]) for i in range(2) for j in range(2)) == 0,
            "zero-mass sum")
    # Example 3: separate bases on A^2 have only the zero fiber solution
    u_pts = ((0, 0), (1, 0), (0, 1))
    w_pts = ((2, 0), (0, 3), (1, 1))

    def solve3(pts, target):
        m = [[Q(1), Q(1), Q(1), Q(1)],
             [Q(pts[0][0]), Q(pts[1][0]), Q(pts[2][0]), Q(target[0])],
             [Q(pts[0][1]), Q(pts[1][1]), Q(pts[2][1]), Q(target[1])]]
        for c in range(3):
            p = next(r for r in range(c, 3) if m[r][c])
            m[c], m[p] = m[p], m[c]
            lead = m[c][c]
            m[c] = [x / lead for x in m[c]]
            for r in range(3):
                if r != c and m[r][c]:
                    f = m[r][c]
                    m[r] = [x - f * y for x, y in zip(m[r], m[c])]
        return [m[r][3] for r in range(3)]

    alpha = [solve3(w_pts, (-x, -y)) for x, y in u_pts]
    beta = list(zip(*(solve3(u_pts, (-x, -y)) for x, y in w_pts)))
    require(alpha == [[-3, -2, 6], [-5, -3, 9], [-4, -3, 8]], "example 3 alpha")
    require([list(r) for r in beta] == [[3, 4, 3], [-2, 0, -1], [0, -3, -1]], "example 3 beta")
    eqs = []
    for a in range(3):
        for coord in range(2):
            eqs.append({3 * a + b: u_pts[a][coord] + w_pts[b][coord] for b in range(3)})
    for b in range(3):
        for coord in range(2):
            eqs.append({3 * a + b: u_pts[a][coord] + w_pts[b][coord] for a in range(3)})
    require(rank(eqs) == 9, "example 3 full rank 9")
    # Section 6 moment-curve pure-residual identities at m=1 and m=2
    for t1 in (-2, -1, 0, 1, 3):
        r1, r2 = t1, t1 * t1 - 1
        require(r1 * r1 - r2 == 1, "curve m=1")
    for t1, t2 in product((-1, 0, 1, 2), repeat=2):
        r1, r2, r3 = t1 + t2, t1 ** 2 + t2 ** 2, t1 ** 3 + t2 ** 3 - 1
        require(Q(3, 2) * r1 * r2 - Q(1, 2) * (r1 ** 3) - r3 == 1, "curve m=2")
    return "Small examples: Ex 1-3, zero-mass obstruction, A^2 separate-basis rank 9, and m=1,2 moment identities OK"


def solve_base(rows, p):
    a = [list(r) + [Q(b)] for r, b in zip(rows, p, strict=True)]
    pivots = []
    for j in range(28):
        t = len(pivots)
        match = next((k for k in range(t, len(a)) if a[k][j]), None)
        if match is None:
            continue
        a[t], a[match] = a[match], a[t]
        a[t] = [x / a[t][j] for x in a[t]]
        for k, r in enumerate(a):
            if k != t and r[j]:
                a[k] = [x - r[j] * y for x, y in zip(r, a[t])]
        pivots.append(j)
    require(len(pivots) == 7 and not any(any(r) for r in a[7:]), "base rank")
    free = [j for j in range(28) if j not in pivots]
    q = [Q(0)] * 28
    K = [[Q(j == k) for k in free] for j in range(28)]
    for row, j in zip(a, pivots):
        q[j] = row[-1]
        K[j] = [-row[k] for k in free]
    require([dot(r, q) for r in rows] == p and sum(q) == 3, "Cq")
    require(all(not dot(r, v) for r in rows for v in zip(*K)), "CK")
    return q, K, pivots, free


def generate_weights():
    parents = []
    all_words = set(combinations_with_replacement(range(9), 3))
    col = sorted(w for w in all_words if len({k % 3 for k in w}) == 3)
    require(len(col) == 27 and len(all_words) - len(col) == 138, "ambient basis")
    for t in range(3, 31):
        coeff = (1 - 2 * t - t * t, 1 + 2 * t - t * t, 1 + t * t)
        factors = [{3 * i + j: Q(x, 3 * prod(coeff) if j == 0 else 1)
                    for i, x in enumerate(coeff)} for j in range(3)]
        require(rank(factors) == 3, "factor rank")
        poly = {}
        for picks in product(*(f.items() for f in factors)):
            word = tuple(sorted(i for i, _ in picks))
            poly[word] = poly.get(word, 0) + prod(x for _, x in picks)
        require(set(poly) == set(col) and not any(poly.get(w) for w in all_words - set(col)), "words")
        parents.append([poly[w] for w in col])
    p = [int(len({k // 3 for k in w}) == 3) for w in col]
    require(sum(p) == 6, "matchings")
    q, K, piv, free = solve_base(list(zip(*parents)), p)
    I = range(21)
    J = range(28)
    h = [[Q(0)] * 21 for _ in I]
    pairs = (((a, b), {j: 2 * K[i][a] * K[i][b] for j, i in enumerate(piv)})
             for a, b in choose(I, 2))
    for (a, b), val in columns(pairs, [q[i] * (1 - q[i]) for i in piv]).items():
        h[a][b] = h[b][a] = val
    KH = [[dot(u, v) for v in h] for u in K]
    H = [[dot(u, v) for v in K] for u in KH]
    require(all(H[i][i] == q[i] * (1 - q[i]) for i in J), "diagonal")
    g = [[[Q(1)] * 21 for _ in I] for _ in I]
    for a, b in product(I, repeat=2):
        g[a][a][b] = g[a][b][a] = g[b][a][a] = h[a][b]
    target = [(1 - 2 * q[i]) * H[i][j] - dot(K[i], [dot(K[i], r) for r in g[a]])
              for i in piv for a, j in enumerate(free)]

    def corrections():
        for a, b, c in choose(I, 3):
            v = {}
            for pos, i in enumerate(piv):
                row = K[i]
                for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
                    v[21 * pos + x] = 2 * row[y] * row[z]
            yield (a, b, c), v

    delta = columns(corrections(), target)
    require(len(delta) == 147, "third rank")
    for key, val in delta.items():
        for a, b, c in permutations(key):
            g[a][b][c] += val
    first = [[[dot(row, line) for line in plane] for plane in g] for row in K]
    second = [[[dot(row, line) for line in zip(*mat)] for row in K] for mat in first]
    G = [[[dot(line, row) for row in K] for line in mat] for mat in second]
    require(all(G[i][i][j] == (1 - 2 * q[i]) * H[i][j] for i, j in product(J, repeat=2)), "G diagonal")
    out = []
    for i, j, k in choose(J, 3):
        w = q[i] * q[j] * q[k] + q[i] * H[j][k] + q[j] * H[i][k] + q[k] * H[i][j] + G[i][j][k]
        out.append(f"{i + 3} {j + 3} {k + 3} {w}\n")
    return "".join(out).encode("ascii")


def independent_check(data):
    """Only the serialized triple list crosses this boundary. Rebuild every coefficient."""
    nodes = range(3, 31)
    weights = {}
    for row in data.decode("ascii").splitlines():
        i, j, k, w = row.split()
        s = (int(i), int(j), int(k))
        require(s not in weights and Q(w), "duplicate or zero weight")
        weights[s] = Q(w)
    require(set(weights) == set(choose(nodes, 3)) and len(weights) == 3276, "triple set")
    require(sum(w == 1 for w in weights.values()) == 1183, "unit count")
    D = lcm(*(w.denominator for w in weights.values()))
    W = {s: w.numerator * (D // w.denominator) for s, w in weights.items()}
    require(sum(W.values()) == D and sum(x < 0 for x in W.values()) * 6 == 6336, "mass/signs")
    a = {t: (2 - (t + 1) ** 2, 2 - (t - 1) ** 2, t * t + 1) for t in nodes}
    den = {t: 3 * prod(a[t]) for t in nodes}
    d = lcm(*den.values())
    require((len(str(D)), len(str(d))) == (146, 86), "denominator digits")
    words = ["".join(r) for r in product("123", repeat=3)]
    P = {r: d * int(len(set(r)) == 3) for r in words}
    B = {t: {r: (d // den[t]) * prod(a[t][int(i) - 1] for i in r) for r in words} for t in nodes}
    require(all(B[t]["333"] > 0 and all(3 * B[t][r] == d for r in words if P[r]) for t in nodes),
            "matching or sign")
    for triple in W:
        x, y, z = [[B[i][r] for r in ("333", "133", "113")] for i in triple]
        determinant = sum(x[i] * (y[j] * z[k] - y[k] * z[j]) for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)))
        require(determinant != 0, "dependent triple")
    count = worst = 0
    for i, j in choose(nodes, 2):
        extensions = [(k, W[tuple(sorted((i, j, k)))]) for k in nodes if k not in (i, j)]
        require(len(extensions) == 26, "fiber size")
        for r in words:
            n = sum(w * (B[i][r] + B[j][r] + B[k][r] - P[r]) for k, w in extensions)
            worst = max(worst, abs(n))
            count += 1
    require((count, worst) == (10206, 0), "integer fibers")
    U = {i: Q(B[i]["333"], d) for i in nodes}
    V = {i: Q(B[i]["133"], d) for i in nodes}
    levels = set()
    total = [Q(0)] * 6
    seen = 0
    for i, j in permutations(nodes, 2):
        x, y, z, v = U[i], U[j], V[i], V[j]
        h1 = 1 / (1 + x ** 4 + y ** 6)
        h2 = 1 / (x * v - y * z)
        h3 = (1 if x > y else -1) / (1 + (x * y + z * v) ** 8)
        h4 = 1 / (1 + x ** 6)
        H = 1 + ((13 * B[i]["113"] + 17 * B[j]["222"]) // d) ** 2
        levels.add(H)
        sums = [Q(0)] * 6
        for k in nodes:
            if k in (i, j):
                continue
            triple = tuple(sorted((i, j, k)))
            b, c, r = (Q(sum(B[t][u] for t in triple) - P[u], d) for u in ("333", "133", "111"))
            tests = (h1 * b, h2 * c, h3 * (b + 2 * c), h4 * b * b, b / (U[i] + U[j] + U[k]), H * r)
            require(all(tests) and tests[4] == 1, "pointwise tests")
            for t, value in enumerate(tests):
                sums[t] += W[triple] * value
            seen += 1
        for k, value in enumerate(sums):
            total[k] += value
    require(seen == 19656 and len(levels) == 19 and total == [0, 0, 0, 0, 6 * D, 0], "weighted tests")
    digest = sha256(data).hexdigest()
    require(digest == "1e2dcb9ed841eebdd5c242214dbceac4188fc6f4bc5fe78eb8fed49d5feec660", "weight hash")
    return (
        "Rational pool: 28 products, C rank 7, correction ranks 7/147, 3276 triples, "
        "1183 unit weights, 19656 orders, 6336 negative, mass 1\n"
        f"Weight rows (ASCII LF) SHA-256 {digest}\n"
        "Independent integers: D/d digits 146/86, 378 pairs x 27 = 10206, max abs 0; "
        "2268 ordered fibers x (27+138) = 374220 coordinates by symmetry\n"
        "Tests: 0,0,0,0,1; floor 0 (19 levels); all six nonzero at every ordered triple"
    )


def koszul(m, p, M, c, distinct=False):
    N = p * M
    points = []
    for j in range(N):
        if distinct:
            tail = [(j + 2) ** k for k in range(1, p)]
            points.append([1 - sum(tail)] + tail)
        else:
            points.append([int(j // M == a) for a in range(p)])
    if distinct:
        require(all(rank([dict(enumerate(x)) for x in subset]) == p
                    for subset in choose(points + [c], p)), "lifted independence")

    def masks(r):
        return [sum(1 << j for j in S) for t in range(r + 1) for S in choose(range(N), t)]

    def multiply(a, S):
        v = {S: -c[a]}
        for j, x in enumerate(points):
            T = S | (1 << j)
            v[T] = v.get(T, 0) + x[a]
        return {k: val for k, val in v.items() if val}

    first = {(a, S): multiply(a, S) for a in range(p) for S in masks(m - 1)}
    if not distinct and M == 2 * m - 1:
        def falling_q(val, s):
            out = Q(1)
            for j in range(s):
                out *= (val - j)
            return out

        lam = {}
        for T in masks(m):
            val = Q(1)
            for a in range(p):
                cnt = sum(1 for j in range(a * M, (a + 1) * M) if (T >> j) & 1)
                val *= falling_q(Q(c[a]), cnt) / falling_q(Q(M), cnt)
            lam[T] = val
        require(lam[0] == 1, "design unit")
        require(all(sum(lam[T] * v for T, v in col.items()) == 0 for col in first.values()),
                "design kills im d1")
    second = []
    for a, b in choose(range(p), 2):
        for S in masks(m - 2):
            col = {(b, T): x for T, x in first[a, S].items()}
            col.update({(a, T): -x for T, x in first[b, S].items()})
            residual = {}
            for key, x in col.items():
                for T, v in first[key].items():
                    residual[T] = residual.get(T, 0) + x * v
            require(not any(residual.values()), "d1 d2")
            second.append(col)
    r1, r2 = rank(first.values()), rank(second)
    aug_rk = rank([*first.values(), {0: 1}])
    if distinct and M == 2 * m - 1:
        all_m = masks(m)
        idx_of = {mask: idx for idx, mask in enumerate(all_m)}
        sys_rows = []
        for col in first.values():
            row = [Q(0)] * (len(all_m) + 1)
            for T, val in col.items():
                row[idx_of[T]] = Q(val)
            sys_rows.append(row)
        unit_row = [Q(0)] * (len(all_m) + 1)
        unit_row[idx_of[0]] = Q(1)
        unit_row[-1] = Q(1)
        sys_rows.append(unit_row)
        piv_cols = []
        r_ptr = 0
        n_vars = len(all_m)
        for col_i in range(n_vars):
            hit = next((k for k in range(r_ptr, len(sys_rows)) if sys_rows[k][col_i]), None)
            if hit is None:
                continue
            sys_rows[r_ptr], sys_rows[hit] = sys_rows[hit], sys_rows[r_ptr]
            inv = 1 / sys_rows[r_ptr][col_i]
            sys_rows[r_ptr] = [x * inv for x in sys_rows[r_ptr]]
            for k in range(len(sys_rows)):
                if k != r_ptr and sys_rows[k][col_i]:
                    fac = sys_rows[k][col_i]
                    sys_rows[k] = [x - fac * y for x, y in zip(sys_rows[k], sys_rows[r_ptr])]
            piv_cols.append(col_i)
            r_ptr += 1
        require(not any(row[-1] and not any(row[:-1]) for row in sys_rows), "inconsistent moved design")
        lam_vec = [Q(0)] * n_vars
        for r_idx, col_i in enumerate(piv_cols):
            lam_vec[col_i] = sys_rows[r_idx][-1]
        lam_map = {mask: lam_vec[idx_of[mask]] for mask in all_m}
        require(lam_map[0] == 1, "moved design unit")
        require(all(sum(lam_map[T] * v for T, v in col.items()) == 0 for col in first.values()),
                "moved design kills d1")
        fact_m = prod(range(1, m + 1))
        measure = {}
        for S in choose(range(N), m):
            mask = sum(1 << j for j in S)
            w = lam_map[mask] / fact_m
            if w:
                for order in permutations(S):
                    measure[order] = measure.get(order, Q(0)) + w
        require(sum(measure.values()) == 1 and len(measure) <= prod(N - j for j in range(m)),
                "moved measure mass/support")
        for omit in range(m):
            fibers = {}
            for tbl, w in measure.items():
                eta = tbl[:omit] + tbl[omit + 1:]
                res = [sum(points[j][a] for j in tbl) - Q(c[a]) for a in range(p)]
                acc = fibers.setdefault(eta, [Q(0)] * p)
                for a in range(p):
                    acc[a] += w * res[a]
            require(all(all(v == 0 for v in vec) for vec in fibers.values()), "moved fiber cancellation")
    return r1, r2, aug_rk, len(first) - r1 - r2


def check_tables():
    table = {
        (2, 2): [(13, 1, 14, 0), (7, 1, 8, 2), (9, 1, 10, 0)],
        (2, 3): [(27, 3, 28, 0), (16, 3, 17, 2), (18, 3, 19, 0)],
        (3, 2): [(101, 11, 102, 0), (63, 9, 64, 2), (65, 9, 66, 0)],
    }
    for (m, p), expected in table.items():
        mid = [m - 1, 1] + [0] * (p - 2)
        frac = [Q(a, 2 * p + 1) for a in range(1, p)]
        frac.append(m - sum(frac))
        got = [koszul(m, p, 2 * m - 1, mid), koszul(m, p, 2 * m - 2, mid), koszul(m, p, 2 * m - 2, frac)]
        require(got == expected == [koszul(m, p, 2 * m - 1, frac), *got[1:]], "Koszul ranks")
        require(koszul(m, p, 2 * m - 1, frac, True) == got[0], "moved rank")
    require(koszul(1, 3, 0, [1, 0, 0]) == (1, 0, 1, 2), "empty blocks")
    require(koszul(3, 1, 4, [3])[-1] == 0, "single block")
    for n, expected in [(3, Q(1, 720)), (4, Q(-223, 705600)), (5, Q(1227199, 28449792000))]:
        nodes = range(2, n + 4)
        delta = {t: Q(t, prod(t - s for s in nodes if s != t)) for t in nodes}

        def moment(e):
            return sum(x * Q(t) ** e for t, x in delta.items())

        require(not any(moment(e) for e in range(-1, n)), "vanishing moment")
        require(moment(1 - n) == expected, "corner")
    return (
        "Koszul: all 9 table entries, 6 Grigoriev designs, 3 moved pools, empty and single blocks OK\n"
        "Torus: 3 vanishing rules (n=3,4,5), exact corners 1/720, -223/705600, 1227199/28449792000 OK"
    )


def check_boundaries():
    cols = []
    for values, rhs in [([1] * 6, 2), (range(6), 0), ([1] * 6, 3)]:
        for mask in [0] + [1 << j for j in range(6)]:
            col = {mask: -rhs}
            for j, x in enumerate(values):
                u = mask | (1 << j)
                col[u] = col.get(u, 0) + x
            cols.append(col)
    require(rank(cols) == rank(cols + [{0: 1}]) == 18, "non-affine rank")
    sums = [sum((-1) ** ((s & (511 ^ m)).bit_count()) for s in range(512)) for m in range(512)]
    count = 0
    for choices in combinations_with_replacement(range(10), 10):
        mask = 0
        for j in choices:
            if j:
                mask ^= 1 << (j - 1)
        require(sums[mask] == 512 * int(len(set(choices)) == 10), "sign identity")
        count += 1
    require(count == comb(19, 10) == 92378, "sign classes")
    return "Affine negative control: 18/18; order 10: 512 signs, 512 masks, 92378 row-count vectors"


def main():
    ast_zero_float_guard()
    lines = [
        check_small_examples(),
        check_tables(),
        check_boundaries(),
        independent_check(generate_weights()),
        "PASS (Paper 2 exact-rational tables and independent 3,276-triple verification)",
        "",
    ]
    sys.stdout.buffer.write("\n".join(lines).encode("ascii"))


if __name__ == "__main__":
    main()
