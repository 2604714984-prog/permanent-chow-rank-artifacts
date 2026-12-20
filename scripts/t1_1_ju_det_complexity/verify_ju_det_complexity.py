#!/usr/bin/env python3
"""Standalone exact zero-float algebraic verification script.

Verifies from raw definitions over Z / Q / F_2 (pure Python standard library only):
  1. Universal path-matrix determinantal representations det(M_{r,d}) = F_{r,d}
     via full multivariate polynomial expansion for (r,d) in
     {(3,2),(3,3),(3,4),(3,5),(4,2),(4,3)} (including 13x13 M_{3,5}).
  2. Cyclic bidiagonal representations det(C_d) = F_{2,d} for d in {2,3,4,5}.
  3. Symmetric path-matrix representations det(S_{r,d}) = F_{r,d} of size
     2*r*(d-1)+1 via full multivariate polynomial determinant for
     (r,d) in {(2,2),(2,3),(3,2),(3,3)} (including 13x13 S_{3,3}), plus U*U^{-1}=I.
  4. Exact integral 6x6 alternating matrix A_6(X) with Pf(A_6(X)) = perm_3(X)
     expanded directly over all 15 perfect matchings of K_6 (plus det(A_6) = perm_3^2),
     and exact integral 8x8 affine alternating matrix A'_8(X) with Pf(A'_8(X)) = F_{3,3}(X)
     expanded directly over all 105 perfect matchings of K_8 (plus unimodular congruence
     P^T A'_8 P = diag(-J, D + B^T J B) identically in Z[X]).
  5. Exact 13x13 symmetric affine matrix S_13(X) with det(S_13(X)) = perm_3(X)
     verified by full multivariate polynomial determinant over Q[X] (zero sampling).
  6. Three-way multiplier matrices for perm_3 and F_{3,3}:
       det(M_6) = l^3 * perm_3,   det(M_5) = (a*d + b*c) * perm_3,
       det(M'_6) = l^3 * F_{3,3}, det(M'_5) = r*s * F_{3,3},
     plus exact normal Hessian determinant det(Q_6(l,r,s)) = -4 * l^2 * r^2 * s^2
     and Glynn's 4-term identity for perm_3.
  7. Signed lower-Hessenberg matrix det(Htilde_n) = H_n for n = 2, 3, 4, 5, 6.
  8. Zero-inverse Pfaffian congruence P_2^T A P_2 (Proposition 2.3):
     - Full symbolic multivariate polynomial identity over Z[a, c_1, w_2, B] for 6x6
       (15 indeterminates: verifies both the block matrix P_2^T A P_2 and
       Pf(A) = Pf(P_2^T A P_2) = (a + c_1^T w_2) * Pf(B) identically over every
       commutative ring, including Q, F_2, and all singular B);
     - Exact numeric matrix-congruence spot-checks for 8x8 over Q (5 instances)
       and 6x6 over F_2 (16 instances varying a in {0,1} independently across
       singular and nonsingular B).

All checks use explicit RuntimeError guards (cannot be stripped by `python -O`).
Runs deterministically under `python -I -B -S` with forced Unix LF stdout.
"""
from __future__ import annotations

import ast
import itertools
import sys
from fractions import Fraction
from pathlib import Path

# Enforce Unix LF stdout on all platforms (including Windows).
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")


def require(cond: bool, msg: str) -> None:
    """Runtime check unaffected by python -O optimization."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def ast_zero_float_self_guard() -> None:
    """Verify this script contains zero float/complex literals or calls."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=__file__)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise RuntimeError(f"Forbidden float/complex constant at line {node.lineno}")
        if (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id in {"float", "complex"}
        ):
            raise RuntimeError(f"Forbidden float/complex call at line {node.lineno}")


# ---------------------------------------------------------------------------
# Exact multivariate polynomial ring Q[x_0, x_1, ...] represented as
# dict[tuple[tuple[int, int], ...], Fraction] (sparse sorted (var_idx, exp)).
# ---------------------------------------------------------------------------
Poly = dict[tuple[tuple[int, int], ...], Fraction]
ZERO: Poly = {}
ONE: Poly = {(): Fraction(1)}


def poly_const(c: int | Fraction) -> Poly:
    f = Fraction(c)
    return {} if f == 0 else {(): f}


def poly_var(idx: int, coeff: int | Fraction = 1) -> Poly:
    f = Fraction(coeff)
    return {} if f == 0 else {((idx, 1),): f}


def poly_add(a: Poly, b: Poly, sign: int = 1) -> Poly:
    out = dict(a)
    for m, c in b.items():
        val = out.get(m, Fraction(0)) + sign * c
        if val == 0:
            out.pop(m, None)
        else:
            out[m] = val
    return out


def poly_neg(a: Poly) -> Poly:
    return {m: -c for m, c in a.items()}


def poly_scale(a: Poly, s: int | Fraction) -> Poly:
    f = Fraction(s)
    if f == 0:
        return {}
    return {m: c * f for m, c in a.items()}


def mon_mul(
    m1: tuple[tuple[int, int], ...], m2: tuple[tuple[int, int], ...]
) -> tuple[tuple[int, int], ...]:
    if not m1:
        return m2
    if not m2:
        return m1
    i = j = 0
    res: list[tuple[int, int]] = []
    n1, n2 = len(m1), len(m2)
    while i < n1 and j < n2:
        v1, e1 = m1[i]
        v2, e2 = m2[j]
        if v1 == v2:
            res.append((v1, e1 + e2))
            i += 1
            j += 1
        elif v1 < v2:
            res.append((v1, e1))
            i += 1
        else:
            res.append((v2, e2))
            j += 1
    if i < n1:
        res.extend(m1[i:])
    if j < n2:
        res.extend(m2[j:])
    return tuple(res)


def poly_mul(a: Poly, b: Poly) -> Poly:
    if not a or not b:
        return {}
    out: Poly = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = mon_mul(m1, m2)
            val = out.get(m, Fraction(0)) + c1 * c2
            if val == 0:
                out.pop(m, None)
            else:
                out[m] = val
    return out


def poly_det(mat: list[list[Poly]]) -> Poly:
    """Exact sparse Laplace expansion with memoization on column-subset masks."""
    n = len(mat)
    # Reorder rows by increasing number of nonzero entries (keeps track of sign)
    row_order = sorted(range(n), key=lambda r: sum(1 for cell in mat[r] if cell))
    inv = sum(
        1
        for a in range(n)
        for b in range(a + 1, n)
        if row_order[a] > row_order[b]
    )
    reordered = [mat[r] for r in row_order]
    nz_cols = [[c for c in range(n) if reordered[r][c]] for r in range(n)]
    memo: dict[tuple[int, int], Poly] = {}

    def rec(row: int, col_mask: int) -> Poly:
        if row == n:
            return ONE
        key = (row, col_mask)
        if key in memo:
            return memo[key]
        total: Poly = {}
        for c in nz_cols[row]:
            bit = 1 << c
            if col_mask & bit:
                # Parity = number of active columns strictly before c
                before = (col_mask & (bit - 1)).bit_count()
                sub = rec(row + 1, col_mask ^ bit)
                if sub:
                    prod = poly_mul(reordered[row][c], sub)
                    total = poly_add(total, prod, sign=-1 if (before & 1) else 1)
        memo[key] = total
        return total

    res = rec(0, (1 << n) - 1)
    return poly_neg(res) if (inv & 1) else res


def poly_mat_mul(A: list[list[Poly]], B: list[list[Poly]]) -> list[list[Poly]]:
    m, k, n = len(A), len(A[0]), len(B[0])
    out = [[ZERO for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for t in range(k):
            if not A[i][t]:
                continue
            for j in range(n):
                if B[t][j]:
                    out[i][j] = poly_add(out[i][j], poly_mul(A[i][t], B[t][j]))
    return out


def inv_upper_unitriangular(U: list[list[Poly]]) -> list[list[Poly]]:
    """Exact inverse of an upper unitriangular polynomial matrix U = I - A."""
    n = len(U)
    for i in range(n):
        require(U[i][i] == ONE, "U diagonal must be 1")
        for j in range(i):
            require(not U[i][j], "U must be upper unitriangular")
    inv = [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]
    for j in range(n):
        for i in range(j - 1, -1, -1):
            acc: Poly = {}
            for k in range(i + 1, j + 1):
                if U[i][k] and inv[k][j]:
                    acc = poly_add(acc, poly_mul(U[i][k], inv[k][j]))
            inv[i][j] = poly_neg(acc)
    # Independent matrix-product check U * inv = I
    prod = poly_mat_mul(U, inv)
    for u in range(n):
        for v in range(n):
            require(prod[u][v] == (ONE if u == v else ZERO), "U * Uinv != I")
    return inv


def poly_pfaffian(A: list[list[Poly]]) -> Poly:
    """Exact Pfaffian over all (2s-1)!! perfect matchings of K_{2s}."""
    m = len(A)
    require(m % 2 == 0, "Pfaffian matrix must have even size")
    for i in range(m):
        require(not A[i][i], "Pfaffian matrix must have zero diagonal")
        for j in range(m):
            require(poly_add(A[i][j], A[j][i]) == ZERO, "Pfaffian matrix must be skew-symmetric")

    def perm_sign(seq: list[int]) -> int:
        inv = 0
        for a in range(len(seq)):
            for b in range(a + 1, len(seq)):
                if seq[a] > seq[b]:
                    inv += 1
        return -1 if (inv & 1) else 1

    matchings: list[list[tuple[int, int]]] = []

    def gen(avail: list[int], cur: list[tuple[int, int]]) -> None:
        if not avail:
            matchings.append(list(cur))
            return
        u = avail[0]
        rest = avail[1:]
        for idx, v in enumerate(rest):
            cur.append((u, v))
            gen(rest[:idx] + rest[idx + 1 :], cur)
            cur.pop()

    gen(list(range(m)), [])
    total: Poly = {}
    for pairs in matchings:
        seq = [x for pair in pairs for x in pair]
        sgn = perm_sign(seq)
        term = ONE
        for u, v in pairs:
            term = poly_mul(term, A[u][v])
            if not term:
                break
        if term:
            total = poly_add(total, term, sign=sgn)
    return total


def pfaffian_mod2(A: list[list[int]]) -> int:
    """Exact Pfaffian over F_2 (alternating matrix: zero diagonal, A[i][j]==A[j][i])."""
    m = len(A)
    require(m % 2 == 0, "even size required")
    for i in range(m):
        require((A[i][i] & 1) == 0, "F_2 alternating matrix must have zero diagonal")
        for j in range(m):
            require(((A[i][j] - A[j][i]) & 1) == 0, "F_2 alternating matrix must be symmetric")

    acc = 0

    def gen(avail: list[int], prod: int) -> None:
        nonlocal acc
        if not prod:
            return
        if not avail:
            acc ^= 1
            return
        u = avail[0]
        rest = avail[1:]
        for idx, v in enumerate(rest):
            if A[u][v] & 1:
                gen(rest[:idx] + rest[idx + 1 :], 1)

    gen(list(range(m)), 1)
    return acc


def solve_linear_fraction(B: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    """Exact rational Gaussian elimination solving B * w = rhs."""
    n = len(B)
    aug = [B[i][:] + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require(piv is not None, "Singular matrix in rational Gaussian elimination")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for c_idx in range(col, n + 1):
            aug[col][c_idx] /= pv
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for c_idx in range(col, n + 1):
                    aug[r][c_idx] -= fac * aug[col][c_idx]
    return [aug[i][n] for i in range(n)]


# ---------------------------------------------------------------------------
# Builders for F_{r,d}, perm_3, lower-Hessenberg H_n
# ---------------------------------------------------------------------------
def build_F_rd(r: int, d: int) -> Poly:
    total: Poly = {}
    for i in range(r):
        term = ONE
        for j in range(d):
            term = poly_mul(term, poly_var(i * d + j))
        total = poly_add(total, term)
    return total


def build_path_matrix(r: int, d: int) -> tuple[list[list[Poly]], list[Poly], list[Poly], list[list[Poly]]]:
    """Build size r*(d-1)+1 path matrix M_{r,d} = [[0, -b^T], [c, I - A]]."""
    m = r * (d - 1)
    b = [ZERO] * m
    c = [ZERO] * m
    U = [[ONE if u == v else ZERO for v in range(m)] for u in range(m)]
    for i in range(r):
        base = i * (d - 1)
        b[base] = poly_var(i * d + 0)
        for step in range(d - 2):
            U[base + step][base + step + 1] = poly_var(i * d + step + 1, -1)
        c[base + d - 2] = poly_var(i * d + d - 1)
    M = [[ZERO for _ in range(m + 1)] for _ in range(m + 1)]
    for j in range(m):
        M[0][j + 1] = poly_neg(b[j])
        M[j + 1][0] = c[j]
    for u in range(m):
        for v in range(m):
            M[u + 1][v + 1] = U[u][v]
    return M, b, c, U


def build_cyclic_bidiag(d: int) -> list[list[Poly]]:
    """Build size d cyclic bidiagonal matrix C_d with det(C_d) = F_{2,d}."""
    M = [[ZERO for _ in range(d)] for _ in range(d)]
    for j in range(d):
        M[j][j] = poly_var(j)
    for j in range(d - 1):
        M[j][j + 1] = poly_var(d + j)
    sgn = -1 if ((d - 1) & 1) else 1
    M[d - 1][0] = poly_var(2 * d - 1, sgn)
    return M


def build_symmetric_path_matrix(r: int, d: int) -> tuple[list[list[Poly]], list[Poly], list[list[Poly]]]:
    """Build size 2*r*(d-1)+1 symmetric matrix S_{r,d} with det(S_{r,d}) = F_{r,d}."""
    _, b, c, U = build_path_matrix(r, d)
    m = r * (d - 1)
    alpha = Fraction(-1 if ((m + 1) & 1) else 1, 2)
    h = [poly_scale(ci, alpha) for ci in c] + list(b)
    S = [[ZERO for _ in range(2 * m + 1)] for _ in range(2 * m + 1)]
    for j in range(2 * m):
        S[0][j + 1] = h[j]
        S[j + 1][0] = h[j]
    for u in range(m):
        for v in range(m):
            S[1 + u][1 + m + v] = U[u][v]
            S[1 + m + v][1 + u] = U[u][v]
    return S, h, U


def build_perm_n(n: int, mask_fn=None) -> Poly:
    total: Poly = {}
    for perm in itertools.permutations(range(n)):
        if mask_fn is not None and not all(mask_fn(i, perm[i]) for i in range(n)):
            continue
        term = ONE
        for i in range(n):
            term = poly_mul(term, poly_var(i * n + perm[i]))
        total = poly_add(total, term)
    return total


def main() -> int:
    ast_zero_float_self_guard()
    print("AST_ZERO_FLOAT_GUARD: PASS")

    # 1. Universal path matrices M_{r,d} (ALL via full multivariate poly_det + Schur)
    for r, d in [(3, 2), (3, 3), (3, 4), (3, 5), (4, 2), (4, 3)]:
        M, b, c, U = build_path_matrix(r, d)
        F_rd = build_F_rd(r, d)
        Uinv = inv_upper_unitriangular(U)
        m = r * (d - 1)
        schur: Poly = {}
        for u in range(m):
            if not b[u]:
                continue
            for v in range(m):
                if Uinv[u][v] and c[v]:
                    schur = poly_add(schur, poly_mul(b[u], poly_mul(Uinv[u][v], c[v])))
        require(schur == F_rd, f"Schur mismatch for M_{{{r},{d}}}")
        dM = poly_det(M)
        require(dM == F_rd, f"Full poly_det mismatch for M_{{{r},{d}}}")
        print(f"PATH_MATRIX M_{{{r},{d}}} size={len(M)} (full_poly_det+schur): PASS")

    # 2. Cyclic bidiagonal matrices C_d for F_{2,d}
    for d in (2, 3, 4, 5):
        Cd = build_cyclic_bidiag(d)
        require(poly_det(Cd) == build_F_rd(2, d), f"C_{d} determinant mismatch")
        print(f"CYCLIC_BIDIAG C_{d} size={d} (full_poly_det): PASS")

    # 3. Symmetric path matrices S_{r,d} (ALL via full multivariate poly_det + Schur)
    for r, d in [(2, 2), (2, 3), (3, 2), (3, 3)]:
        S, h, U = build_symmetric_path_matrix(r, d)
        sz = len(S)
        for i in range(sz):
            for j in range(sz):
                require(S[i][j] == S[j][i], f"S_{{{r},{d}}} not symmetric")
        F_rd = build_F_rd(r, d)
        m = r * (d - 1)
        Uinv = inv_upper_unitriangular(U)
        h1, h2 = h[:m], h[m:]
        qform: Poly = {}
        for u in range(m):
            if not h2[u]:
                continue
            for v in range(m):
                if Uinv[u][v] and h1[v]:
                    qform = poly_add(qform, poly_mul(h2[u], poly_mul(Uinv[u][v], h1[v])))
        sgn = -1 if ((m + 1) & 1) else 1
        require(poly_scale(qform, Fraction(2 * sgn)) == F_rd, f"Schur mismatch for S_{{{r},{d}}}")
        require(poly_det(S) == F_rd, f"Full poly_det mismatch for S_{{{r},{d}}}")
        print(f"SYMMETRIC_PATH S_{{{r},{d}}} size={sz} (full_poly_det+schur): PASS")

    # 4. Exact 6x6 integral skew-symmetric Pfaffian matrix A_6(X) for perm_3(X)
    X = [[poly_var(3 * i + j) for j in range(3)] for i in range(3)]
    P3 = build_perm_n(3)
    A6 = [
        [ZERO, ZERO, poly_neg(X[0][1]), X[0][2], X[0][0], ZERO],
        [ZERO, ZERO, X[1][1], X[1][2], ZERO, X[1][0]],
        [X[0][1], poly_neg(X[1][1]), ZERO, ZERO, X[2][1], X[2][1]],
        [poly_neg(X[0][2]), poly_neg(X[1][2]), ZERO, ZERO, X[2][2], poly_neg(X[2][2])],
        [poly_neg(X[0][0]), ZERO, poly_neg(X[2][1]), poly_neg(X[2][2]), ZERO, X[2][0]],
        [ZERO, poly_neg(X[1][0]), poly_neg(X[2][1]), X[2][2], poly_neg(X[2][0]), ZERO],
    ]
    pf_A6 = poly_pfaffian(A6)
    require(pf_A6 == P3, "Pf(A_6) != perm_3")
    det_A6 = poly_det(A6)
    require(det_A6 == poly_mul(P3, P3), "det(A_6) != perm_3^2")
    print(f"PFAFFIAN_A6_PERM3 size=6x6 terms_pf={len(pf_A6)} terms_det={len(det_A6)}: PASS")

    # 4b. Exact 8x8 integral affine alternating matrix A'_8(X) with Pf(A'_8(X)) = F_{3,3}(X)
    # Coordinates: l, r, s, t, a, b, u, c, d = x00..x22 (F_{3,3} = lrs + tab + ucd)
    l_v, r_v, s_v, t_v, a_v, b_v, u_v, c_v, d_v = [poly_var(i) for i in range(9)]
    F33_let = poly_add(
        poly_add(poly_mul(poly_mul(l_v, r_v), s_v), poly_mul(poly_mul(t_v, a_v), b_v)),
        poly_mul(poly_mul(u_v, c_v), d_v),
    )
    B_a8 = [
        [ZERO, c_v, ZERO, a_v],
        [ZERO, b_v, d_v, ZERO],
        [ZERO, ZERO, d_v, poly_scale(s_v, -1)],
        [ZERO, ZERO, r_v, a_v],
    ]
    A8p = [[ZERO for _ in range(8)] for _ in range(8)]
    A8p[0][1], A8p[1][0] = poly_const(-1), ONE
    A8p[2][3], A8p[3][2] = poly_const(-1), ONE
    for i in range(4):
        for j in range(4):
            A8p[i][4 + j] = B_a8[i][j]
            A8p[4 + j][i] = poly_scale(B_a8[i][j], -1)
    D_row0 = [ZERO, l_v, t_v, u_v]
    for j in range(1, 4):
        A8p[4][4 + j] = D_row0[j]
        A8p[4 + j][4] = poly_scale(D_row0[j], -1)
    for i in range(8):
        require(A8p[i][i] == ZERO, f"A'_8 diagonal {i} nonzero")
        for j in range(8):
            require(A8p[i][j] == poly_scale(A8p[j][i], -1), f"A'_8 not alternating at ({i},{j})")
    pf_A8p = poly_pfaffian(A8p)
    require(pf_A8p == F33_let, "Pf(A'_8) != F_{3,3}")
    # Also verify unimodular congruence P^T A'_8 P = diag(-J, D + B^T J B) over Z[X]
    # where P = [[I_4, -J B], [0, I_4]] and J = diag(J_2, J_2)
    J_mat = [[ZERO for _ in range(4)] for _ in range(4)]
    J_mat[0][1], J_mat[1][0] = ONE, poly_const(-1)
    J_mat[2][3], J_mat[3][2] = ONE, poly_const(-1)
    P_a8 = [[ONE if i == j else ZERO for j in range(8)] for i in range(8)]
    for i in range(4):
        for j in range(4):
            acc = ZERO
            for k_idx in range(4):
                if J_mat[i][k_idx] and B_a8[k_idx][j]:
                    acc = poly_add(acc, poly_mul(J_mat[i][k_idx], B_a8[k_idx][j]))
            P_a8[i][4 + j] = poly_scale(acc, -1)
    AP_a8 = [[ZERO for _ in range(8)] for _ in range(8)]
    for i in range(8):
        for j in range(8):
            acc = ZERO
            for k_idx in range(8):
                if A8p[i][k_idx] and P_a8[k_idx][j]:
                    acc = poly_add(acc, poly_mul(A8p[i][k_idx], P_a8[k_idx][j]))
            AP_a8[i][j] = acc
    Cong_a8 = [[ZERO for _ in range(8)] for _ in range(8)]
    for i in range(8):
        for j in range(8):
            acc = ZERO
            for k_idx in range(8):
                if P_a8[k_idx][i] and AP_a8[k_idx][j]:
                    acc = poly_add(acc, poly_mul(P_a8[k_idx][i], AP_a8[k_idx][j]))
            Cong_a8[i][j] = acc
    # Build expected full 8x8 matrix diag(-J, D + B^T J B) and assert all 64 entries identically
    Expected_a8 = [[ZERO for _ in range(8)] for _ in range(8)]
    for i in range(4):
        for j in range(4):
            Expected_a8[i][j] = poly_scale(J_mat[i][j], -1)
    for j in range(1, 4):
        Expected_a8[4][4 + j] = D_row0[j]
        Expected_a8[4 + j][4] = poly_scale(D_row0[j], -1)
    Expected_a8[5][6] = poly_mul(c_v, d_v)
    Expected_a8[6][5] = poly_scale(Expected_a8[5][6], -1)
    Expected_a8[5][7] = poly_scale(poly_mul(a_v, b_v), -1)
    Expected_a8[7][5] = poly_scale(Expected_a8[5][7], -1)
    Expected_a8[6][7] = poly_mul(r_v, s_v)
    Expected_a8[7][6] = poly_scale(Expected_a8[6][7], -1)
    for i in range(8):
        for j in range(8):
            require(Cong_a8[i][j] == Expected_a8[i][j], f"A'_8 congruence mismatch at ({i},{j})")
    print(f"PFAFFIAN_A8P_F33 size=8x8 terms_pf={len(pf_A8p)} (105 matchings + full 64-entry Z[X] congruence): PASS")

    # 5. Exact 13x13 symmetric affine matrix S_13(X) for perm_3(X) via FULL poly_det
    l, r_, s = X[0][0], X[0][1], X[0][2]
    t, a, b = X[1][0], X[1][1], X[1][2]
    u, c, d = X[2][0], X[2][1], X[2][2]
    N = [
        [ZERO, s, r_],
        [s, ZERO, l],
        [r_, l, ZERO],
    ]
    B6 = [[ONE if i == j else ZERO for j in range(6)] for i in range(6)]
    for i in range(3):
        for j in range(3):
            B6[i][3 + j] = poly_neg(N[i][j])
    B6inv = inv_upper_unitriangular(B6)
    v6 = [t, a, b, ZERO, ZERO, ZERO]
    u06 = [ZERO, ZERO, ZERO, u, c, d]
    h12 = [poly_scale(x, Fraction(-1, 2)) for x in u06] + v6
    S13 = [[ZERO for _ in range(13)] for _ in range(13)]
    for j in range(12):
        S13[0][j + 1] = h12[j]
        S13[j + 1][0] = h12[j]
    for i in range(6):
        for j in range(6):
            S13[1 + i][7 + j] = B6[i][j]
            S13[7 + j][1 + i] = B6[i][j]
    for i in range(13):
        for j in range(13):
            require(S13[i][j] == S13[j][i], "S_13 not symmetric")
    schur13: Poly = {}
    for i in range(6):
        if not v6[i]:
            continue
        for j in range(6):
            if B6inv[i][j] and u06[j]:
                schur13 = poly_add(schur13, poly_mul(v6[i], poly_mul(B6inv[i][j], u06[j])))
    require(schur13 == P3, "S_13 Schur complement mismatch")
    require(poly_det(S13) == P3, "S_13 full poly_det mismatch")
    print("SYMMETRIC_S13_PERM3 size=13x13 (full_poly_det+schur): PASS")

    # 6. Three-way multiplier matrices for perm_3 and F_{3,3}, Q_6, and Glynn 4-term identity
    two_u = poly_scale(u, 2)
    two_s = poly_scale(s, 2)
    M6_P3 = [
        [ZERO, poly_neg(a), poly_neg(c), poly_neg(r_), ZERO, ZERO],
        [d, l, ZERO, ZERO, poly_neg(u), ZERO],
        [b, ZERO, l, ZERO, poly_neg(t), ZERO],
        [ZERO, poly_neg(t), poly_neg(u), l, ZERO, poly_neg(t)],
        [s, ZERO, ZERO, ZERO, l, ZERO],
        [ZERO, ZERO, ZERO, ZERO, two_u, l],
    ]
    require(poly_det(M6_P3) == poly_mul(poly_mul(l, poly_mul(l, l)), P3), "det(M_6) mismatch")
    M5_P3 = [
        [l, poly_neg(r_), poly_neg(s), ZERO, two_s],
        [t, a, poly_neg(b), ZERO, ZERO],
        [u, c, d, ZERO, ZERO],
        [t, ZERO, ZERO, a, poly_neg(b)],
        [ZERO, ZERO, ZERO, c, d],
    ]
    q_mult = poly_add(poly_mul(a, d), poly_mul(b, c))
    require(poly_det(M5_P3) == poly_mul(q_mult, P3), "det(M_5) mismatch")

    Q6 = [[ZERO for _ in range(6)] for _ in range(6)]
    for i in range(3):
        for j in range(3):
            Q6[i][3 + j] = N[i][j]
            Q6[3 + i][j] = N[i][j]
    expected_Q6 = poly_scale(poly_mul(poly_mul(l, l), poly_mul(poly_mul(r_, r_), poly_mul(s, s))), -4)
    require(poly_det(Q6) == expected_Q6, "det(Q_6) mismatch")

    F33 = poly_add(poly_add(poly_mul(l, poly_mul(r_, s)), poly_mul(t, poly_mul(a, b))), poly_mul(u, poly_mul(c, d)))
    M6_F33 = [
        [ZERO, poly_neg(r_), poly_neg(t), ZERO, poly_neg(u), ZERO],
        [s, l, ZERO, ZERO, ZERO, ZERO],
        [ZERO, ZERO, l, poly_neg(a), ZERO, ZERO],
        [b, ZERO, ZERO, l, ZERO, ZERO],
        [ZERO, ZERO, ZERO, ZERO, l, poly_neg(c)],
        [d, ZERO, ZERO, ZERO, ZERO, l],
    ]
    require(poly_det(M6_F33) == poly_mul(poly_mul(l, poly_mul(l, l)), F33), "det(M'_6) mismatch")
    M5_F33 = [
        [l, poly_neg(a), ZERO, poly_neg(c), ZERO],
        [ZERO, r_, poly_neg(t), ZERO, ZERO],
        [b, ZERO, s, ZERO, ZERO],
        [ZERO, ZERO, ZERO, r_, poly_neg(u)],
        [d, ZERO, ZERO, ZERO, s],
    ]
    require(poly_det(M5_F33) == poly_mul(poly_mul(r_, s), F33), "det(M'_5) mismatch")

    # Glynn 4-term identity for perm_3 (valid in every char != 2)
    glynn4: Poly = {}
    for eps in (1, -1):
        for delt in (1, -1):
            prod = ONE
            for j in range(3):
                lin = poly_add(poly_add(X[0][j], poly_scale(X[1][j], eps)), poly_scale(X[2][j], delt))
                prod = poly_mul(prod, lin)
            glynn4 = poly_add(glynn4, prod, sign=eps * delt)
    require(poly_scale(glynn4, Fraction(1, 4)) == P3, "Glynn 4-term identity mismatch")
    print("MULTIPLIER_MATRICES perm_3(M_6,M_5,Q_6,Glynn4) & F_{3,3}(M'_6,M'_5): PASS")

    # 7. Signed lower-Hessenberg permanent H_n = det(Htilde_n) for n = 2..6
    for n in range(2, 7):
        Hn = build_perm_n(n, mask_fn=lambda i, j: j <= i + 1)
        Htilde = [[ZERO for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if j <= i:
                    Htilde[i][j] = poly_var(i * n + j)
                elif j == i + 1:
                    Htilde[i][j] = poly_var(i * n + j, -1)
        require(poly_det(Htilde) == Hn, f"Htilde_{n} determinant mismatch")
        require(len(Hn) == (1 << (n - 1)), f"H_{n} term count mismatch")
        print(f"LOWER_HESSENBERG_SIGN H_{n} terms={len(Hn)}: PASS")

    # 8a. Full symbolic multivariate zero-inverse Pfaffian congruence P_2^T A P_2 (6x6 over Z)
    # 15 indeterminates: a (0), c1[0..3] (1..4), w2[0..3] (5..8), B[i][j] for 0<=i<j<4 (9..14)
    a_sym = poly_var(0)
    c1_sym = [poly_var(1 + i) for i in range(4)]
    w2_sym = [poly_var(5 + i) for i in range(4)]
    B_sym = [[ZERO for _ in range(4)] for _ in range(4)]
    idx_b = 9
    for i in range(4):
        for j in range(i + 1, 4):
            B_sym[i][j] = poly_var(idx_b)
            B_sym[j][i] = poly_scale(B_sym[i][j], -1)
            idx_b += 1
    c2_sym = [ZERO for _ in range(4)]
    for i in range(4):
        acc = ZERO
        for j in range(4):
            acc = poly_add(acc, poly_mul(B_sym[i][j], w2_sym[j]))
        c2_sym[i] = acc
    A_sym = [[ZERO for _ in range(6)] for _ in range(6)]
    A_sym[0][1] = a_sym
    A_sym[1][0] = poly_scale(a_sym, -1)
    for i in range(4):
        A_sym[2 + i][0] = c1_sym[i]
        A_sym[0][2 + i] = poly_scale(c1_sym[i], -1)
        A_sym[2 + i][1] = c2_sym[i]
        A_sym[1][2 + i] = poly_scale(c2_sym[i], -1)
        for j in range(4):
            A_sym[2 + i][2 + j] = B_sym[i][j]
    P2_sym = [[ONE if i == j else ZERO for j in range(6)] for i in range(6)]
    for i in range(4):
        P2_sym[2 + i][1] = poly_scale(w2_sym[i], -1)
    # Compute C_sym = P2_sym^T * A_sym * P2_sym symbolically over Z
    AP2_sym = [[ZERO for _ in range(6)] for _ in range(6)]
    for i in range(6):
        for j in range(6):
            acc = ZERO
            for k in range(6):
                if A_sym[i][k] and P2_sym[k][j]:
                    acc = poly_add(acc, poly_mul(A_sym[i][k], P2_sym[k][j]))
            AP2_sym[i][j] = acc
    C_sym = [[ZERO for _ in range(6)] for _ in range(6)]
    for i in range(6):
        for j in range(6):
            acc = ZERO
            for k in range(6):
                if P2_sym[k][i] and AP2_sym[k][j]:
                    acc = poly_add(acc, poly_mul(P2_sym[k][i], AP2_sym[k][j]))
            C_sym[i][j] = acc
    pivot_sym = a_sym
    for i in range(4):
        pivot_sym = poly_add(pivot_sym, poly_mul(c1_sym[i], w2_sym[i]))
    require(C_sym[0][1] == pivot_sym and C_sym[1][0] == poly_scale(pivot_sym, -1), "Symbolic P2^T A P2 (0,1) mismatch")
    for i in range(6):
        require(C_sym[i][i] == ZERO, f"Symbolic P2^T A P2 diagonal {i} nonzero")
    for i in range(4):
        require(C_sym[1][2 + i] == ZERO and C_sym[2 + i][1] == ZERO, "Symbolic P2^T A P2 row/col 1 not eliminated")
        require(C_sym[2 + i][0] == c1_sym[i] and C_sym[0][2 + i] == poly_scale(c1_sym[i], -1), "Symbolic P2^T A P2 c1 block mismatch")
        for j in range(4):
            require(C_sym[2 + i][2 + j] == B_sym[i][j], "Symbolic P2^T A P2 B block mismatch")
    pf_A_sym = poly_pfaffian(A_sym)
    pf_C_sym = poly_pfaffian(C_sym)
    pf_B_sym = poly_pfaffian(B_sym)
    rhs_sym = poly_mul(pivot_sym, pf_B_sym)
    require(pf_A_sym == pf_C_sym and pf_A_sym == rhs_sym, "Symbolic 6x6 Pfaffian congruence identity mismatch")
    print(f"PFAFFIAN_CONGRUENCE_SYMBOLIC_Z 6x6 terms={len(pf_A_sym)}: PASS")

    # 8b. Exact numeric matrix-congruence spot-checks: 8x8 over Q (5pts) and 6x6 over F_2 (16pts)
    sz = 8
    m_sub = sz - 2
    for seed in range(1, 6):
        a_val = Fraction(seed * 3 + 1)
        c1 = [Fraction((seed * (i + 2) + 5) % 13 - 6) for i in range(m_sub)]
        w2 = [Fraction((seed * (i + 5) + 3) % 17 - 8, 3) for i in range(m_sub)]
        B_num = [[Fraction(0) for _ in range(m_sub)] for _ in range(m_sub)]
        for k_blk in range(0, m_sub, 2):
            B_num[k_blk][k_blk + 1], B_num[k_blk + 1][k_blk] = Fraction(1), Fraction(-1)
        for i in range(m_sub):
            for j in range(i + 1, m_sub):
                delta = Fraction(((seed + i + 2 * j) % 7) - 3, 5)
                B_num[i][j] += delta
                B_num[j][i] -= delta
        # Set c2 = B_num * w2 directly (works even if B_num were singular)
        c2 = [sum(B_num[i][j] * w2[j] for j in range(m_sub)) for i in range(m_sub)]
        A_num = [[Fraction(0) for _ in range(sz)] for _ in range(sz)]
        A_num[0][1], A_num[1][0] = a_val, -a_val
        for i in range(m_sub):
            A_num[2 + i][0], A_num[0][2 + i] = c1[i], -c1[i]
            A_num[2 + i][1], A_num[1][2 + i] = c2[i], -c2[i]
            for j in range(m_sub):
                A_num[2 + i][2 + j] = B_num[i][j]
        P2_num = [[Fraction(1) if i == j else Fraction(0) for j in range(sz)] for i in range(sz)]
        for i in range(m_sub):
            P2_num[2 + i][1] = -w2[i]
        AP2_num = [[sum(A_num[i][k] * P2_num[k][j] for k in range(sz)) for j in range(sz)] for i in range(sz)]
        C_num = [[sum(P2_num[k][i] * AP2_num[k][j] for k in range(sz)) for j in range(sz)] for i in range(sz)]
        pivot_val = a_val + sum(c1[i] * w2[i] for i in range(m_sub))
        require(C_num[0][1] == pivot_val and C_num[1][0] == -pivot_val, "8x8 Q P2^T A P2 pivot mismatch")
        for i in range(sz):
            require(C_num[i][i] == 0, "8x8 Q P2^T A P2 diagonal nonzero")
        for i in range(m_sub):
            require(C_num[1][2 + i] == 0 and C_num[2 + i][1] == 0, "8x8 Q P2^T A P2 row/col 1 nonzero")
        pf_A = poly_pfaffian([[poly_const(v) for v in row] for row in A_num]).get((), Fraction(0))
        pf_C = poly_pfaffian([[poly_const(v) for v in row] for row in C_num]).get((), Fraction(0))
        pf_B = poly_pfaffian([[poly_const(v) for v in row] for row in B_num]).get((), Fraction(0))
        rhs = pf_B * pivot_val
        require(pf_A == pf_C and pf_A == rhs, "Zero-inverse Pfaffian congruence failed for 8x8")
        # Also verify solve_linear_fraction(B_num, c2) == w2
        w2_back = solve_linear_fraction(B_num, c2)
        require(w2_back == w2, "Gaussian elimination inverse check failed for 8x8")
    print("PFAFFIAN_CONGRUENCE_Q_SPOTCHECK 8x8 (5pts, explicit P2^T A P2): PASS")

    # Characteristic 2 spot-checks (varying a_f2 independently across singular and nonsingular B)
    f2_nonsing_a_seen: set[int] = set()
    f2_sing_a_seen: set[int] = set()
    for seed in range(1, 9):
        c1_f2 = [((seed >> i) ^ (i + 1)) & 1 for i in range(4)]
        w2_f2 = [((seed >> (i + 1)) ^ i) & 1 for i in range(4)]
        B_f2 = [[0 for _ in range(4)] for _ in range(4)]
        for i in range(4):
            for j in range(i + 1, 4):
                bit = ((seed + i * 3 + j) >> 1) & 1
                B_f2[i][j] = B_f2[j][i] = bit
        c2_f2 = [sum(B_f2[i][j] * w2_f2[j] for j in range(4)) & 1 for i in range(4)]
        pf_B_f2 = pfaffian_mod2(B_f2)
        for a_f2 in (0, 1):
            if pf_B_f2:
                f2_nonsing_a_seen.add(a_f2)
            else:
                f2_sing_a_seen.add(a_f2)
            A_f2 = [[0 for _ in range(6)] for _ in range(6)]
            A_f2[0][1] = A_f2[1][0] = a_f2
            for i in range(4):
                A_f2[2 + i][0] = A_f2[0][2 + i] = c1_f2[i]
                A_f2[2 + i][1] = A_f2[1][2 + i] = c2_f2[i]
                for j in range(4):
                    A_f2[2 + i][2 + j] = B_f2[i][j]
            P2_f2 = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
            for i in range(4):
                P2_f2[2 + i][1] = w2_f2[i]
            AP2_f2 = [[sum(A_f2[i][k] * P2_f2[k][j] for k in range(6)) & 1 for j in range(6)] for i in range(6)]
            C_f2 = [[sum(P2_f2[k][i] * AP2_f2[k][j] for k in range(6)) & 1 for j in range(6)] for i in range(6)]
            pivot_f2 = (a_f2 + sum(c1_f2[i] * w2_f2[i] for i in range(4))) & 1
            require(C_f2[0][1] == pivot_f2 and C_f2[1][0] == pivot_f2, "6x6 F2 P2^T A P2 pivot mismatch")
            for i in range(6):
                require(C_f2[i][i] == 0, "6x6 F2 P2^T A P2 diagonal nonzero")
            for i in range(4):
                require(C_f2[1][2 + i] == 0 and C_f2[2 + i][1] == 0, "6x6 F2 P2^T A P2 row/col 1 nonzero")
            pf_A_f2 = pfaffian_mod2(A_f2)
            pf_C_f2 = pfaffian_mod2(C_f2)
            rhs_f2 = (pf_B_f2 * pivot_f2) & 1
            require(pf_A_f2 == pf_C_f2 and pf_A_f2 == rhs_f2, "Zero-inverse Pfaffian congruence failed over F_2")
    require(f2_nonsing_a_seen == {0, 1} and f2_sing_a_seen == {0, 1}, "F_2 coverage incomplete")
    print("PFAFFIAN_CONGRUENCE_F2_SPOTCHECK 6x6 (16pts, a in {0,1}, sing+nonsing B): PASS")

    print("ALL_CHECKS_PASSED: TRUE")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
