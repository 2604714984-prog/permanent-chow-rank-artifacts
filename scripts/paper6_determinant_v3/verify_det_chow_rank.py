#!/usr/bin/env python3
"""
Standalone, zero-floating-point companion verification script for:
  "The Chow Rank of the Determinant Exceeds 2^{n-1}"

Uses ONLY Python standard library exact arithmetic (int, fractions.Fraction,
math.comb, and exact Gaussian rationals Q(i)). An AST self-check verifies zero
floating-point literals, zero true-division '/' operators, zero float/complex
calls, zero negative integer powers, and zero float-returning math functions.

Run cleanly with:
  python -I -B -S anc/verify_det_chow_rank.py
"""

import ast
from fractions import Fraction
from itertools import combinations, permutations
import math
import sys


def require(cond, msg="verification failed"):
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def ast_guard():
    """Verify this script contains zero float/complex arithmetic, '/' division, or assert statements."""
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    allowed_imports = {"ast", "fractions", "itertools", "math", "sys"}
    allowed_math_attrs = {"comb"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise RuntimeError("assert statement forbidden (use require)")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                require(alias.name in allowed_imports, f'Forbidden import: {alias.name}')
        elif isinstance(node, ast.ImportFrom):
            require(node.module in allowed_imports, f'Forbidden import from: {node.module}')
        elif isinstance(node, ast.Constant) and type(node.value).__name__ in {"float", "complex"}:
            raise RuntimeError(f"Float/complex literal forbidden: {node.value!r}")
        elif isinstance(node, ast.Div):
            raise RuntimeError("True division '/' forbidden (use Fraction or //)")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            raise RuntimeError("True division '/=' forbidden")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            require(isinstance(node.right, ast.Constant) and isinstance(node.right.value, int) and (node.right.value >= 0), 'Only nonnegative integer exponents allowed')
        elif isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "math":
            require(node.attr in allowed_math_attrs, f'Forbidden math attribute: math.{node.attr}')
        elif isinstance(node, ast.Name) and node.id in {"float", "complex", "Decimal"}:
            raise RuntimeError(f"Forbidden type name: {node.id}")


def ceil_div(num, den):
    require(den > 0, 'den > 0')
    return (num + den - 1) // den


def ceil_frac(f):
    require(isinstance(f, Fraction), 'isinstance(f, Fraction)')
    return ceil_div(f.numerator, f.denominator)


def rref_rank_Q(mat):
    """Exact rank of a matrix over Q (list of lists of Fraction/int)."""
    if not mat or not mat[0]:
        return 0
    A = [[Fraction(x) for x in row] for row in mat]
    nrows, ncols = len(A), len(A[0])
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1, 1) * Fraction(A[r][c].denominator, A[r][c].numerator)
        A[r] = [x * inv for x in A[r]]
        for i in range(nrows):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(ncols)]
        r += 1
        if r == nrows:
            break
    return r


def det3_Q(M):
    """Exact determinant of a 3x3 matrix over Q."""
    require(len(M) == 3 and all((len(row) == 3 for row in M)), 'len(M) == 3 and all((len(row) == 3 for row in M))')
    a, b, c = Fraction(M[0][0]), Fraction(M[0][1]), Fraction(M[0][2])
    d, e, f = Fraction(M[1][0]), Fraction(M[1][1]), Fraction(M[1][2])
    g, h, i = Fraction(M[2][0]), Fraction(M[2][1]), Fraction(M[2][2])
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


class Qi:
    """Exact Gaussian rational a + b*i with a, b in Q."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = Fraction(re)
        self.im = Fraction(im)

    def __add__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o)
        return Qi(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o)
        return Qi(self.re - o.re, self.im - o.im)

    def __neg__(self):
        return Qi(-self.re, -self.im)

    def __mul__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o)
        return Qi(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def is_zero(self):
        return self.re == 0 and self.im == 0

    def inv(self):
        norm = self.re * self.re + self.im * self.im
        require(norm != 0, 'norm != 0')
        inv_norm = Fraction(norm.denominator, norm.numerator)
        return Qi(self.re * inv_norm, -self.im * inv_norm)

    def __eq__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o)
        return self.re == o.re and self.im == o.im

    def __repr__(self):
        return f"({self.re}+{self.im}i)"


QI_ZERO = Qi(0, 0)
QI_ONE = Qi(1, 0)
QI_I = Qi(0, 1)


def rref_rank_Qi(mat):
    """Exact rank of a matrix over Q(i)."""
    if not mat or not mat[0]:
        return 0
    A = [[x if isinstance(x, Qi) else Qi(x) for x in row] for row in mat]
    nrows, ncols = len(A), len(A[0])
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if not A[i][c].is_zero():
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = A[r][c].inv()
        A[r] = [x * inv for x in A[r]]
        for i in range(nrows):
            if i != r and not A[i][c].is_zero():
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(ncols)]
        r += 1
        if r == nrows:
            break
    return r


def poly_diff(poly, var_idx):
    """Differentiate sparse polynomial dict[tuple_of_sorted_vars -> Fraction]."""
    out = {}
    for mon, coeff in poly.items():
        cnt = mon.count(var_idx)
        if cnt:
            pos = mon.index(var_idx)
            new_mon = mon[:pos] + mon[pos + 1:]
            val = out.get(new_mon, Fraction(0)) + coeff * cnt
            if val == 0:
                out.pop(new_mon, None)
            else:
                out[new_mon] = val
    return out


def poly_add(p1, p2, scale=Fraction(1)):
    out = dict(p1)
    for m, c in p2.items():
        v = out.get(m, Fraction(0)) + c * scale
        if v == 0:
            out.pop(m, None)
        else:
            out[m] = v
    return out


def perm_sign(p):
    inv = 0
    n = len(p)
    for i in range(n):
        for j in range(i + 1, n):
            if p[i] > p[j]:
                inv += 1
    return 1 if (inv % 2 == 0) else -1


def build_det_or_perm(n, mode):
    """Build det_n, perm_n, or perm_{A_n} as sparse polynomial in variables 0..n^2-1."""
    poly = {}
    for p in permutations(range(n)):
        sgn = perm_sign(p)
        if mode == "det":
            c = Fraction(sgn)
        elif mode == "perm":
            c = Fraction(1)
        elif mode == "perm_An":
            if sgn != 1:
                continue
            c = Fraction(1)
        else:
            raise ValueError(mode)
        mon = tuple(sorted(r * n + p[r] for r in range(n)))
        poly[mon] = c
    return poly


def solve_in_basis(target_polys, basis_polys):
    """Express each target polynomial in the linearly independent basis_polys; verify exact span."""
    monoms = sorted({m for p in basis_polys + target_polys for m in p})
    k = len(basis_polys)
    nrows = len(monoms)
    # Verify basis is linearly independent
    B_mat = [[basis_polys[j].get(monoms[i], Fraction(0)) for j in range(k)] for i in range(nrows)]
    require(rref_rank_Q(B_mat) == k, 'rref_rank_Q(B_mat) == k')
    # Solve B * x = t via exact augmented RREF for all targets at once
    nt = len(target_polys)
    aug = [
        [basis_polys[j].get(monoms[i], Fraction(0)) for j in range(k)]
        + [target_polys[t].get(monoms[i], Fraction(0)) for t in range(nt)]
        for i in range(nrows)
    ]
    r = 0
    for c in range(k):
        piv = None
        for i in range(r, nrows):
            if aug[i][c] != 0:
                piv = i
                break
        require(piv is not None, 'piv is not None')
        aug[r], aug[piv] = aug[piv], aug[r]
        inv = Fraction(aug[r][c].denominator, aug[r][c].numerator)
        aug[r] = [x * inv for x in aug[r]]
        for i in range(nrows):
            if i != r and aug[i][c] != 0:
                f = aug[i][c]
                aug[i] = [aug[i][j] - f * aug[r][j] for j in range(k + nt)]
        r += 1
    # Ensure zero inconsistency rows
    for i in range(k, nrows):
        for t in range(nt):
            require(aug[i][k + t] == 0, 'Target polynomial not in basis span')
    # Return k x nt matrix
    return [[aug[i][k + t] for t in range(nt)] for i in range(k)]


# ---------------------------------------------------------------------------
# Check 1: All numerical sequences in Table 1 and Theorems 1, 2, 4, 5 (n=2..15)
# ---------------------------------------------------------------------------
def check_1_sequences():
    """Verify exact Table 1 sequences and closed-form Phi*(n) identities for n=2..15."""
    thm1_seq = []
    phi_star_ceil_seq = []
    thm4_seq = []
    m_gt_seq = []

    for n in range(2, 16):
        C = [math.comb(n, j) for j in range(n + 1)]
        d = [math.comb(n - 1, j) for j in range(n)]
        cmid = math.comb(n, n // 2)
        Gn = 1 << (n - 1)

        # Theorem 1 identity and bound
        num_det = math.comb(2 * n, n) - math.comb(2 * n - 2, n - 1)
        require(num_det == sum((C[j] ** 2 for j in range(n + 1))) - sum((d[j] ** 2 for j in range(n))), 'num_det == sum((C[j] ** 2 for j in range(n + 1))) - sum((d[j] ** 2 for j in range(n)))')
        require(num_det * (4 * n - 2) == (3 * n - 2) * math.comb(2 * n, n), 'num_det * (4 * n - 2) == (3 * n - 2) * math.comb(2 * n, n)')
        lb1 = ceil_div(num_det, cmid)
        if n >= 3:
            require(lb1 > Gn, 'lb1 > Gn')
        thm1_seq.append(lb1)

        # Theorem 2 Phi*(n) closed form vs direct sum
        phi_direct = Fraction(1 << n, 1) - sum(
            Fraction(d[j] * d[j], min(C[j], C[j + 1])) for j in range(n)
        )
        if n % 2 == 0:
            k = n // 2
            phi_closed = Fraction(6 * k - 1, 4 * k) * Gn - Fraction(math.comb(2 * k, k), 4)
        else:
            k = (n - 1) // 2
            phi_closed = Fraction(3 * n - 1, 2 * n) * Gn - Fraction(n - 1, 2 * n) * math.comb(n - 1, k)
        require(phi_direct == phi_closed, f'Phi* mismatch at n={n}')
        phi_star_ceil_seq.append(ceil_frac(phi_direct))

        # Theorem 4 mixed perm_n + lambda det_n bound (n >= 4)
        if n >= 4:
            # Verify exact sum_{j=0}^{n-1} min(C_j, C_{j+1})^2 = C(2n,n) - cmid^2
            s_min = sum(min(C[j], C[j + 1]) ** 2 for j in range(n))
            require(s_min == math.comb(2 * n, n) - cmid * cmid, 's_min == math.comb(2 * n, n) - cmid * cmid')
            num_mix = num_det + cmid * cmid - (4 * n - 2)
            lb4 = ceil_div(num_mix, cmid)
            thm4_seq.append(lb4)

        # Theorem 5 forced inflated-kernel count m_>(n) (n >= 3)
        if n >= 3:
            mgt = ceil_div(num_det - Gn * cmid, Gn - cmid)
            m_gt_seq.append(mgt)

    # Cross-check exact Table 1 values (n=2..12) and verify n=13..15 consistency
    require(thm1_seq[:11] == [2, 5, 9, 19, 34, 72, 135, 284, 541, 1128, 2164], 'thm1_seq[:11] == [2, 5, 9, 19, 34, 72, 135, 284, 541, 1128, 2164]')
    require(thm1_seq[11:] == [4486, 8659, 17872], 'thm1_seq[11:] == [4486, 8659, 17872]')
    require(phi_star_ceil_seq[:11] == [2, 5, 10, 20, 41, 83, 167, 339, 680, 1375, 2756], 'phi_star_ceil_seq[:11] == [2, 5, 10, 20, 41, 83, 167, 339, 680, 1375, 2756]')
    require(phi_star_ceil_seq[11:] == [5560, 11138, 22429], 'phi_star_ceil_seq[11:] == [5560, 11138, 22429]')
    require(thm4_seq[:9] == [12, 27, 53, 106, 205, 410, 793, 1589, 3088], 'thm4_seq[:9] == [12, 27, 53, 106, 205, 410, 793, 1589, 3088]')
    require(thm4_seq[9:] == [6202, 12091, 24307], 'thm4_seq[9:] == [6202, 12091, 24307]')
    require(m_gt_seq[:10] == [2, 1, 4, 3, 10, 9, 27, 28, 85, 95], 'm_gt_seq[:10] == [2, 1, 4, 3, 10, 9, 27, 28, 85, 95]')
    require(m_gt_seq[10:] == [281, 337, 962], 'm_gt_seq[10:] == [281, 337, 962]')
    require(m_gt_seq[7] == 28 and m_gt_seq[8] == 85, 'm_gt_seq[7] == 28 and m_gt_seq[8] == 85')

    print("CHECK_1_SEQUENCES_OK")
    print(f"  Thm1(n=2..12): {thm1_seq[:11]}")
    print(f"  Thm2(n=2..12): {phi_star_ceil_seq[:11]}")
    print(f"  Thm4(n=4..12): {thm4_seq[:9]}")
    print(f"  Thm5_m_gt(n=3..12): {m_gt_seq[:10]}")


# ---------------------------------------------------------------------------
# Check 2: Exact apolar ranks of det_2, det_3, det_4, perm_{A_4}, zero-slot controls
# ---------------------------------------------------------------------------
def bool_ker_dim(n, coeffs):
    """Exact kernel dimension of multiplication by sum coeffs[s]*z_s on E = Q[z_1..z_n]/(z_s^2)."""
    subsets = [S for j in range(n + 1) for S in combinations(range(n), j)]
    idx = {S: i for i, S in enumerate(subsets)}
    dim = 1 << n
    M = [[Fraction(0)] * dim for _ in range(dim)]
    for col, S in enumerate(subsets):
        for s in range(n):
            if s not in S and coeffs[s] != 0:
                T = tuple(sorted(S + (s,)))
                M[idx[T]][col] += Fraction(coeffs[s])
    return dim - rref_rank_Q(M)


def check_2_apolar_and_controls():
    """Verify exact apolar dims & L_{alpha,beta} ranks for det_2, det_3, det_4 and perm_{A_4}."""
    for n in (2, 3, 4):
        f = build_det_or_perm(n, "det")
        basis_by_deg = [[f]]
        for j in range(1, n + 1):
            seen = []
            for I in combinations(range(n), j):
                for J in combinations(range(n), j):
                    cur = f
                    for a, b in zip(I, J):
                        cur = poly_diff(cur, a * n + b)
                    seen.append(cur)
            monoms = sorted({m for p in seen for m in p})
            mat = [[p.get(m, Fraction(0)) for m in monoms] for p in seen]
            rk = rref_rank_Q(mat)
            expected_dim = math.comb(n, j) ** 2
            require(rk == expected_dim, f'det_{n} deg {j}: got {rk} != {expected_dim}')
            basis_by_deg.append(seen)

        # Evaluate rank of L_{alpha,beta} on A_j(det_n) -> A_{j+1}(det_n)
        alpha = [Fraction(r + 1) for r in range(n)]
        beta = [Fraction(2 * c + 3) for c in range(n)]
        rks = []
        for j in range(n):
            imgs = []
            for p in basis_by_deg[j]:
                img = {}
                for r in range(n):
                    for c in range(n):
                        dp = poly_diff(p, r * n + c)
                        if dp:
                            img = poly_add(img, dp, alpha[r] * beta[c])
                imgs.append(img)
            monoms = sorted({m for p in imgs for m in p})
            mat = [[p.get(m, Fraction(0)) for m in monoms] for p in imgs]
            rk = rref_rank_Q(mat)
            require(rk == math.comb(n - 1, j) ** 2, 'rk == math.comb(n - 1, j) ** 2')
            rks.append(rk)
        require(sum(rks) == math.comb(2 * n - 2, n - 1), 'sum(rks) == math.comb(2 * n - 2, n - 1)')

    # perm_{A_4}: exact 12-monomial polynomial, check dim partial^2 = 72
    f_a4 = build_det_or_perm(4, "perm_An")
    require(len(f_a4) == 12, 'len(f_a4) == 12')
    d2_polys = []
    for v1 in range(16):
        p1 = poly_diff(f_a4, v1)
        if not p1:
            continue
        for v2 in range(v1, 16):
            p2 = poly_diff(p1, v2)
            if p2:
                d2_polys.append(p2)
    monoms = sorted({m for p in d2_polys for m in p})
    mat = [[p.get(m, Fraction(0)) for m in monoms] for p in d2_polys]
    dim_d2_a4 = rref_rank_Q(mat)
    require(dim_d2_a4 == 72, 'dim_d2_a4 == 72')

    # Remark 1 zero-slot negative controls vs nonvanishing control
    require(bool_ker_dim(4, [1, 2, 3, 5]) == 6, 'bool_ker_dim(4, [1, 2, 3, 5]) == 6')
    require(bool_ker_dim(4, [0, 0, 0, 1]) == 8, 'bool_ker_dim(4, [0, 0, 0, 1]) == 8')
    require(bool_ker_dim(3, [1, 2, 3]) == 3, 'bool_ker_dim(3, [1, 2, 3]) == 3')
    require(bool_ker_dim(3, [0, 0, 1]) == 4, 'bool_ker_dim(3, [0, 0, 1]) == 4')
    require(bool_ker_dim(3, [0, 0, 0]) == 8, 'bool_ker_dim(3, [0, 0, 0]) == 8')

    print("CHECK_2_APOLAR_AND_CONTROLS_OK")
    print(f"  det_2,3,4 apolar ranks exact; dim(d^2 perm_A4)={dim_d2_a4}; zero-slot controls (8>6, 4>3, 8>3) exact")


# ---------------------------------------------------------------------------
# Check 3: Proposition 2 dual LP identity, Lemma 5 matrices & 3x3 minors,
#          Theorem 3 pi_Lambda over Q(i), and B22 subgroup spectrum
# ---------------------------------------------------------------------------
def check_3_det4_proof_components():
    """Verify Prop. 2 LP dual identity, Lem. 5 matrices & 3x3 minors, Thm. 3 pi_Lambda, and B22 spectrum."""
    # (a) Proposition 2 dual LP identity on 9 affinely independent points in Q^8 (0 and e_1..e_8):
    #     uniquely determines all 9 coefficients of this 8-variable affine linear identity.
    test_pts = [[Fraction(0)] * 8] + [
        [Fraction(1 if j == i else 0) for j in range(8)] for i in range(8)
    ]
    for w0, w1, w2, w3, e0, e1, e2, e3 in test_pts:
        lhs = 1 + w0 + 4 * w1 + 6 * w2 + 4 * w3 - e0 - 9 * e1 - 9 * e2 - e3
        rhs = (
            8 + w2
            - (e0 + 1 - w0 - w1)
            - 3 * (3 * e1 + 1 - w1 - Fraction(5, 6) * w2)
            - 3 * (3 * e2 + 1 - Fraction(5, 6) * w2 - w3)
            - (e3 - w3)
        )
        require(lhs == rhs, 'lhs == rhs')
    # Verify equality attainment point w=(1,1,1,1,1), eta=(1,5/18,5/18,1) gives Phi=9
    phi_opt = 16 - (1 + 9 * Fraction(5, 18) + 9 * Fraction(5, 18) + 1)
    require(phi_opt == 9, 'phi_opt == 9')

    # (b) Lemma 5(a): derive both 4x3 matrices of L = d1+d2+d3 directly from polynomials
    #     via poly_diff, verify exact match with manuscript matrices, and compute top 3x3 dets 4 and 12.
    def L_ternary(p):
        out = {}
        for v in (0, 1, 2):
            out = poly_add(out, poly_diff(p, v))
        return out

    # Orbit 1: F1 = y1^2 * y2 * y3; basis B1 = (y1*y2*y3, y1^2*y3, y1^2*y2), B2 = (y2*y3, y1*y3, y1*y2, y1^2)
    B1_orb1 = [{(0, 1, 2): Fraction(1)}, {(0, 0, 2): Fraction(1)}, {(0, 0, 1): Fraction(1)}]
    B2_orb1 = [{(1, 2): Fraction(1)}, {(0, 2): Fraction(1)}, {(0, 1): Fraction(1)}, {(0, 0): Fraction(1)}]
    M_orb1 = solve_in_basis([L_ternary(b) for b in B1_orb1], B2_orb1)
    require(M_orb1 == [[Fraction(1), Fraction(0), Fraction(0)], [Fraction(1), Fraction(2), Fraction(0)], [Fraction(1), Fraction(0), Fraction(2)], [Fraction(0), Fraction(1), Fraction(1)]], 'M_orb1 == [[Fraction(1), Fraction(0), Fraction(0)], [Fraction(1), Fraction(2), Fraction(0)], [Fraction(1), Fraction(0), Fraction(2)], [Fraction(0), Fraction(1), Fraction(1)]]')
    det_orb1 = det3_Q(M_orb1[:3])
    require(det_orb1 == Fraction(4) and rref_rank_Q(M_orb1) == 3, 'det_orb1 == Fraction(4) and rref_rank_Q(M_orb1) == 3')

    # Orbit 2: F2 = y1*y2*(y1+y2)*y3 = y1^2*y2*y3 + y1*y2^2*y3;
    # basis B1 = (d1 F2, d2 F2, d3 F2), B2 = (y2*y3, y1*y3, 2*y1*y2+y2^2, y1^2+2*y1*y2)
    F2 = {(0, 0, 1, 2): Fraction(1), (0, 1, 1, 2): Fraction(1)}
    B1_orb2 = [poly_diff(F2, 0), poly_diff(F2, 1), poly_diff(F2, 2)]
    B2_orb2 = [
        {(1, 2): Fraction(1)},
        {(0, 2): Fraction(1)},
        {(0, 1): Fraction(2), (1, 1): Fraction(1)},
        {(0, 0): Fraction(1), (0, 1): Fraction(2)},
    ]
    M_orb2 = solve_in_basis([L_ternary(b) for b in B1_orb2], B2_orb2)
    require(M_orb2 == [[Fraction(4), Fraction(2), Fraction(0)], [Fraction(2), Fraction(4), Fraction(0)], [Fraction(1), Fraction(0), Fraction(1)], [Fraction(0), Fraction(1), Fraction(1)]], 'M_orb2 == [[Fraction(4), Fraction(2), Fraction(0)], [Fraction(2), Fraction(4), Fraction(0)], [Fraction(1), Fraction(0), Fraction(1)], [Fraction(0), Fraction(1), Fraction(1)]]')
    det_orb2 = det3_Q(M_orb2[:3])
    require(det_orb2 == Fraction(12) and rref_rank_Q(M_orb2) == 3, 'det_orb2 == Fraction(12) and rref_rank_Q(M_orb2) == 3')

    # (c) Theorem 3: pi_Lambda(partial^2 F_i) dimension over Q(i)
    #     For 4x4 matrices A, B, pi_Lambda(A*B) in Lambda^2 K^4 x Lambda^2 K^4 has entry
    #     (r1<r2, c1<c2) equal to A_{r1,c1}B_{r2,c2} + B_{r1,c1}A_{r2,c2} - A_{r1,c2}B_{r2,c1} - B_{r1,c2}A_{r2,c1}.
    pairs4 = list(combinations(range(4), 2))  # 6 pairs

    def pi_lambda_vec(A, B):
        vec = []
        for r1, r2 in pairs4:
            for c1, c2 in pairs4:
                val = (
                    A[r1][c1] * B[r2][c2] + B[r1][c1] * A[r2][c2]
                    - A[r1][c2] * B[r2][c1] - B[r1][c2] * A[r2][c1]
                )
                vec.append(val)
        return vec

    def pi_lambda_dim_product(mats):
        # 6 quadratic derivatives correspond to unordered pairs of remaining 2 factors
        rows_mat = [pi_lambda_vec(mats[a], mats[b]) for a, b in combinations(range(4), 2)]
        return rref_rank_Qi(rows_mat)

    def E_mat(r, c, val=QI_ONE):
        M = [[QI_ZERO] * 4 for _ in range(4)]
        M[r][c] = val
        return M

    def mat_add(A, B, sc=QI_ONE):
        return [[A[r][c] + sc * B[r][c] for c in range(4)] for r in range(4)]

    # Standard B_{2x2}
    b22 = [E_mat(0, 0), E_mat(0, 1), E_mat(1, 0), E_mat(1, 1)]
    require(pi_lambda_dim_product(b22) == 1, 'pi_lambda_dim_product(b22) == 1')

    # Isotropic U_2 x V_2 over Q(i): U_2 = span(e0+i*e1, e2+i*e3), V_2 = span(e0+i*e2, e1+i*e3),
    # with non-rank-one rotated factor basis spanning U_2 x V_2
    u0 = [QI_ONE, QI_I, QI_ZERO, QI_ZERO]
    u1 = [QI_ZERO, QI_ZERO, QI_ONE, QI_I]
    v0 = [QI_ONE, QI_ZERO, QI_I, QI_ZERO]
    v1 = [QI_ZERO, QI_ONE, QI_ZERO, QI_I]

    def outer(u, v):
        return [[u[r] * v[c] for c in range(4)] for r in range(4)]

    G00, G01, G10, G11 = outer(u0, v0), outer(u0, v1), outer(u1, v0), outer(u1, v1)
    iso22 = [
        mat_add(G00, G11, QI_ONE),
        mat_add(G00, G11, QI_I),
        mat_add(G01, G10, QI_ONE),
        mat_add(G01, G10, QI_I),
    ]
    # Verify iso22's 4 factor matrices are linearly independent (height 4)
    require(rref_rank_Qi([[M[r][c] for r in range(4) for c in range(4)] for M in iso22]) == 4, 'rref_rank_Qi([[M[r][c] for r in range(4) for c in range(4)] for M in iso22]) == 4')
    require(pi_lambda_dim_product(iso22) == 1, 'pi_lambda_dim_product(iso22) == 1')

    # Diagonal product achieves full dimension 6
    diag4 = [E_mat(0, 0), E_mat(1, 1), E_mat(2, 2), E_mat(3, 3)]
    require(pi_lambda_dim_product(diag4) == 6, 'pi_lambda_dim_product(diag4) == 6')

    # (d) Exact even-parity subgroup H averaging spectrum on B_{2x2}: (1,1,1,1/3,1/3,1/3)
    #     and explicit verification that z_1 z_4 - z_2 z_3 lies in the 1-eigenspace
    e2_basis = list(combinations(range(4), 2))  # (0,1),(0,2),(0,3),(1,2),(1,3),(2,3)
    e2_idx = {S: i for i, S in enumerate(e2_basis)}
    H_elems = [
        (s0, s1, s2, s3)
        for s0 in (-1, 1)
        for s1 in (-1, 1)
        for s2 in (-1, 1)
        for s3 in (-1, 1)
        if s0 * s1 * s2 * s3 == 1
    ]
    require(len(H_elems) == 8, 'len(H_elems) == 8')
    avg_P = [[Fraction(0)] * 6 for _ in range(6)]
    for lam in H_elems:
        # Build 6x4 matrix M of mu_lam: E_1 -> E_2
        M = [[Fraction(0)] * 4 for _ in range(6)]
        for col in range(4):
            for s in range(4):
                if s != col:
                    pair = (col, s) if col < s else (s, col)
                    M[e2_idx[pair]][col] = Fraction(lam[s])
        # Compute P = M (M^T M)^{-1} M^T over Q
        MtM = [
            [sum(M[r][a] * M[r][b] for r in range(6)) for b in range(4)]
            for a in range(4)
        ]
        # Invert 4x4 MtM via augmented RREF
        aug = [MtM[i] + [Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
        for c in range(4):
            piv = next(i for i in range(c, 4) if aug[i][c] != 0)
            aug[c], aug[piv] = aug[piv], aug[c]
            inv = Fraction(aug[c][c].denominator, aug[c][c].numerator)
            aug[c] = [x * inv for x in aug[c]]
            for i in range(4):
                if i != c and aug[i][c] != 0:
                    f = aug[i][c]
                    aug[i] = [aug[i][j] - f * aug[c][j] for j in range(8)]
        MtM_inv = [row[4:] for row in aug]
        # P = M * MtM_inv * M^T
        tmp = [[sum(M[r][k] * MtM_inv[k][c] for k in range(4)) for c in range(4)] for r in range(6)]
        P = [[sum(tmp[r][k] * M[c][k] for k in range(4)) for c in range(6)] for r in range(6)]
        for r in range(6):
            for c in range(6):
                avg_P[r][c] += P[r][c] * Fraction(1, 8)
    # Verify eigenvalues are (1^3, (1/3)^3): rank(avg_P - I) = 3, rank(avg_P - (1/3)I) = 3,
    # and (avg_P - I)(avg_P - (1/3)I) = 0
    P_m1 = [[avg_P[r][c] - (Fraction(1) if r == c else Fraction(0)) for c in range(6)] for r in range(6)]
    P_m13 = [[avg_P[r][c] - (Fraction(1, 3) if r == c else Fraction(0)) for c in range(6)] for r in range(6)]
    require(rref_rank_Q(P_m1) == 3, 'rref_rank_Q(P_m1) == 3')
    require(rref_rank_Q(P_m13) == 3, 'rref_rank_Q(P_m13) == 3')
    prod_zero = [[sum(P_m1[r][k] * P_m13[k][c] for k in range(6)) for c in range(6)] for r in range(6)]
    require(all((prod_zero[r][c] == 0 for r in range(6) for c in range(6))), 'all((prod_zero[r][c] == 0 for r in range(6) for c in range(6)))')
    # Verify z_1 z_4 - z_2 z_3 (indices (0,3) and (1,2)) lies in the 1-eigenspace
    w_vec = [Fraction(0)] * 6
    w_vec[e2_idx[(0, 3)]] = Fraction(1)
    w_vec[e2_idx[(1, 2)]] = Fraction(-1)
    require([sum((P_m1[r][c] * w_vec[c] for c in range(6))) for r in range(6)] == [Fraction(0)] * 6, '[sum((P_m1[r][c] * w_vec[c] for c in range(6))) for r in range(6)] == [Fraction(0)] * 6')

    print("CHECK_3_DET4_COMPONENTS_OK")
    print(f"  Prop2 LP dual (9 affinely indep pts) exact; Lem5 dets=({det_orb1},{det_orb2}); "
          f"pi_Lambda(B22,iso22,diag)=(1,1,6); B22 H-spectrum=(1^3,(1/3)^3)")


# ---------------------------------------------------------------------------
# Check 4: Proposition 5 Specht involution (-1)^m, n=6 six-cycle mu_v matrix,
#          and balanced complementary pair enumeration for B_{2x2}^k & B_{2x2k}
# ---------------------------------------------------------------------------
def count_balanced_comp_pairs(rc_pairs):
    """Count complementary half-subsets {S, S^c} with identical row and column multisets."""
    n = len(rc_pairs)
    require(n % 2 == 0, 'n % 2 == 0')
    m = n // 2
    count = 0
    for S in combinations(range(n), m):
        if 0 not in S:
            continue
        Sc = tuple(i for i in range(n) if i not in S)
        rows_S = sorted(rc_pairs[i][0] for i in S)
        rows_Sc = sorted(rc_pairs[i][0] for i in Sc)
        cols_S = sorted(rc_pairs[i][1] for i in S)
        cols_Sc = sorted(rc_pairs[i][1] for i in Sc)
        if rows_S == rows_Sc and cols_S == cols_Sc:
            count += 1
    return count


def check_4_general_n_obstructions():
    """Verify P_swap = (-1)^m (m=2,3,4), n=6 six-cycle mu_v inclusion/rank drop, and B_{2x2}^k / B_{2x2k}."""
    for m in (2, 3, 4):
        n = 2 * m
        em1 = list(combinations(range(n), m - 1))
        em = list(combinations(range(n), m))
        em_idx = {S: i for i, S in enumerate(em)}
        # Build mu_1: E_{m-1} -> E_m
        M = [[Fraction(0)] * len(em1) for _ in range(len(em))]
        for col, S in enumerate(em1):
            for s in range(n):
                if s not in S:
                    T = tuple(sorted(S + (s,)))
                    M[em_idx[T]][col] = Fraction(1)
        rk_M = rref_rank_Q(M)
        require(rk_M == len(em1), 'rk_M == len(em1)')
        # Pick S0 = (0,1,...,m-1), Sc = (m,...,2m-1)
        S0 = tuple(range(m))
        Sc = tuple(range(m, n))
        # Check e_{S0} - (-1)^m e_{Sc} lies in im(mu_1), while e_{S0} + (-1)^m e_{Sc} does NOT
        sgn = -1 if (m % 2 == 1) else 1
        vec_in = [Fraction(0)] * len(em)
        vec_in[em_idx[S0]] = Fraction(1)
        vec_in[em_idx[Sc]] = Fraction(-sgn)
        vec_out = [Fraction(0)] * len(em)
        vec_out[em_idx[S0]] = Fraction(1)
        vec_out[em_idx[Sc]] = Fraction(sgn)
        aug_in = [M[r] + [vec_in[r]] for r in range(len(em))]
        aug_out = [M[r] + [vec_out[r]] for r in range(len(em))]
        require(rref_rank_Q(aug_in) == rk_M, 'rref_rank_Q(aug_in) == rk_M')
        require(rref_rank_Q(aug_out) == rk_M + 1, 'rref_rank_Q(aug_out) == rk_M + 1')

    # Explicitly construct n=6 six-cycle F = x11 x12 x22 x23 x33 x31:
    # variables indexed 0..5 -> (0,0),(0,1),(1,1),(1,2),(2,2),(2,0)
    six_rc = [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 0)]
    require(count_balanced_comp_pairs(six_rc) == 1, 'count_balanced_comp_pairs(six_rc) == 1')
    alpha6 = [Fraction(2), Fraction(3), Fraction(5)]
    beta6 = [Fraction(7), Fraction(11), Fraction(13)]
    v6 = [alpha6[r] * beta6[c] for r, c in six_rc]
    e2_6 = list(combinations(range(6), 2))  # 15
    e3_6 = list(combinations(range(6), 3))  # 20
    e3_6_idx = {S: i for i, S in enumerate(e3_6)}
    M6 = [[Fraction(0)] * 15 for _ in range(20)]
    for col, S in enumerate(e2_6):
        for s in range(6):
            if s not in S:
                T = tuple(sorted(S + (s,)))
                M6[e3_6_idx[T]][col] = v6[s]
    require(rref_rank_Q(M6) == 15, 'rref_rank_Q(M6) == 15')
    # Verify z_{024} + z_{135} lies in im(mu_v) (rank stays 15) and quotienting by it drops rank to 14
    w6 = [Fraction(0)] * 20
    w6[e3_6_idx[(0, 2, 4)]] = Fraction(1)
    w6[e3_6_idx[(1, 3, 5)]] = Fraction(1)
    require(rref_rank_Q([M6[r] + [w6[r]] for r in range(20)]) == 15, 'rref_rank_Q([M6[r] + [w6[r]] for r in range(20)]) == 15')
    # Quotient E_3 / <w6>: identify coordinate (1,3,5) with -(0,2,4)
    i_drop = e3_6_idx[(1, 3, 5)]
    i_keep = e3_6_idx[(0, 2, 4)]
    M6_quot = []
    for r in range(20):
        if r == i_drop:
            continue
        if r == i_keep:
            M6_quot.append([M6[i_keep][c] - M6[i_drop][c] for c in range(15)])
        else:
            M6_quot.append(list(M6[r]))
    rk_quot6 = rref_rank_Q(M6_quot)
    require(rk_quot6 == 14, 'rk_quot6 == 14')
    defect6 = Fraction(1, 1) - Fraction(1, 20) - Fraction(rk_quot6, 15)
    require(defect6 == Fraction(1, 60), 'defect6 == Fraction(1, 60)')

    # Explicitly enumerate balanced complementary pairs for B_{2x2}^k and B_{2x2k} at k=1,2
    for k in (1, 2):
        b22k_rc = [
            (2 * a + dr, 2 * a + dc)
            for a in range(k)
            for dr in (0, 1)
            for dc in (0, 1)
        ]
        b2_2k_rc = [(r, c) for r in range(2) for c in range(2 * k)]
        require(count_balanced_comp_pairs(b22k_rc) == 1 << k - 1, 'count_balanced_comp_pairs(b22k_rc) == 1 << k - 1')
        require(count_balanced_comp_pairs(b2_2k_rc) == math.comb(2 * k, k) // 2, 'count_balanced_comp_pairs(b2_2k_rc) == math.comb(2 * k, k) // 2')

    # Check defect formula values for B_{2x2}^k and B_{2x2k} at k=1..4
    b22k_vals = [Fraction(1 << (k - 1), 2 * k * math.comb(4 * k, 2 * k)) for k in range(1, 5)]
    b2_2k_vals = [Fraction(math.comb(2 * k, k), 4 * k * math.comb(4 * k, 2 * k)) for k in range(1, 5)]
    require(b22k_vals == [Fraction(1, 12), Fraction(1, 140), Fraction(1, 1386), Fraction(1, 12870)], 'b22k_vals == [Fraction(1, 12), Fraction(1, 140), Fraction(1, 1386), Fraction(1, 12870)]')
    require(b2_2k_vals == [Fraction(1, 12), Fraction(3, 280), Fraction(5, 2772), Fraction(35, 102960)], 'b2_2k_vals == [Fraction(1, 12), Fraction(3, 280), Fraction(5, 2772), Fraction(35, 102960)]')

    print("CHECK_4_SPECHT_AND_OBSTRUCTIONS_OK")
    print(f"  P_swap=(-1)^m (m=2,3,4); n=6 6-cycle rk_quot={rk_quot6}, defect={defect6}; "
          f"B22^k/B2_2k pair counts (k=1,2) & formulas exact")


# ---------------------------------------------------------------------------
# Check 5: Biaxial Clifford kernel law kappa_D = 2^{n-r} C(r, floor(r/2))
#          at n=3 over Q(i) (including genuinely isotropic column-span check)
# ---------------------------------------------------------------------------
def check_5_clifford_kernel_law():
    """Verify biaxial Clifford kernel law kappa_D = 2^{n-r} C(r, floor(r/2)) at n=3 over Q(i)."""
    # For n=3: b_0 = 2, b = 4; gamma_1 = sigma_x, gamma_2 = sigma_y, gamma_3 = i*gamma_1*gamma_2 = -sigma_z
    # (exact Pauli matrices over Q(i): all square to I_2 and pairwise anticommute)
    I2 = [[QI_ONE, QI_ZERO], [QI_ZERO, QI_ONE]]
    g1 = [[QI_ZERO, QI_ONE], [QI_ONE, QI_ZERO]]
    g2 = [[QI_ZERO, -QI_I], [QI_I, QI_ZERO]]
    g3 = [[-QI_ONE, QI_ZERO], [QI_ZERO, QI_ONE]]
    gam = [g1, g2, g3]

    def mat_mul_2(A, B):
        return [[sum((A[r][k] * B[k][c] for k in range(2)), QI_ZERO) for c in range(2)] for r in range(2)]

    # Verify chirality convention gamma_3 = i * gamma_1 * gamma_2
    g1g2 = mat_mul_2(g1, g2)
    require([[QI_I * g1g2[r][c] for c in range(2)] for r in range(2)] == g3, 'g3 == i*g1*g2')

    # Verify Clifford relations on gam
    for r in range(3):
        require(mat_mul_2(gam[r], gam[r]) == I2, 'mat_mul_2(gam[r], gam[r]) == I2')
        for s in range(r + 1, 3):
            anti = [[mat_mul_2(gam[r], gam[s])[a][b] + mat_mul_2(gam[s], gam[r])[a][b] for b in range(2)] for a in range(2)]
            require(all((anti[a][b].is_zero() for a in range(2) for b in range(2))), 'all((anti[a][b].is_zero() for a in range(2) for b in range(2)))')

    def kron2(A, B):
        return [[A[r // 2][c // 2] * B[r % 2][c % 2] for c in range(4)] for r in range(4)]

    Gamma = [kron2(gam[r], I2) for r in range(3)]
    Delta = [kron2(I2, gam[c]) for c in range(3)]

    def mat_mul_4(A, B):
        return [[sum((A[r][k] * B[k][c] for k in range(4)), QI_ZERO) for c in range(4)] for r in range(4)]

    GD = [[mat_mul_4(Gamma[r], Delta[c]) for c in range(3)] for r in range(3)]

    def eval_kappa_D_n3(row_vecs, alpha_vals, beta_vals):
        """Compute normalized kernel dim of D_{alpha,beta} on E_3 x Q(i)^4 (32-dim)."""
        b = 4
        # Build T_s (4x4) for each row s=0,1,2
        T_list = []
        for s in range(3):
            Ts = [[QI_ZERO] * b for _ in range(b)]
            for c in range(3):
                coeff = row_vecs[s][c] * alpha_vals[s] * beta_vals[c]
                if not coeff.is_zero():
                    for r0 in range(b):
                        for c0 in range(b):
                            Ts[r0][c0] = Ts[r0][c0] + coeff * GD[s][c][r0][c0]
            T_list.append(Ts)
        subsets = [S for j in range(4) for S in combinations(range(3), j)]
        s_idx = {S: i for i, S in enumerate(subsets)}
        dim = 8 * b  # 32
        M = [[QI_ZERO] * dim for _ in range(dim)]
        for col_s, S in enumerate(subsets):
            for s in range(3):
                if s not in S:
                    T = tuple(sorted(S + (s,)))
                    row_s = s_idx[T]
                    Ts = T_list[s]
                    for r0 in range(b):
                        for c0 in range(b):
                            M[row_s * b + r0][col_s * b + c0] = (
                                M[row_s * b + r0][col_s * b + c0] + Ts[r0][c0]
                            )
        ker = dim - rref_rank_Qi(M)
        require(ker % b == 0, 'ker % b == 0')
        return ker // b

    alpha_g = [Qi(2), Qi(3), Qi(5)]
    beta_g = [Qi(7), Qi(11), Qi(13)]

    # Test r = 1 (Glynn), r = 2 (empty anticommutation graph, F = prod(x_{s1} + (s+1)*x_{s2})), r = 3 (diag)
    cases = {
        1: [[QI_ONE, QI_ONE, QI_ONE], [QI_ONE, QI_ONE, QI_ONE], [QI_ONE, QI_ONE, QI_ONE]],
        2: [[QI_ONE, Qi(1), QI_ZERO], [QI_ONE, Qi(2), QI_ZERO], [QI_ONE, Qi(3), QI_ZERO]],
        3: [[QI_ONE, QI_ZERO, QI_ZERO], [QI_ZERO, QI_ONE, QI_ZERO], [QI_ZERO, QI_ZERO, QI_ONE]],
    }
    results = {}
    for r, rv in cases.items():
        kd = eval_kappa_D_n3(rv, alpha_g, beta_g)
        expected = (1 << (3 - r)) * math.comb(r, r // 2)
        require(kd == expected, f'r={r}: got {kd} != {expected}')
        results[r] = kd
    require(results == {1: 4, 2: 4, 3: 3}, 'results == {1: 4, 2: 4, 3: 3}')

    # Test non-real Q(i) rank-2 witness: v_s = (1, (s+1)*i, 0)
    rv_qi2 = [[QI_ONE, Qi(0, s + 1), QI_ZERO] for s in range(3)]
    require(eval_kappa_D_n3(rv_qi2, alpha_g, beta_g) == 4, 'eval_kappa_D_n3(rv_qi2, alpha_g, beta_g) == 4')

    # Test genuinely isotropic rank-1 column span over Q(i): v_s = (1, i, 0) for all s
    # Standard Gram U^T U = 1^2 + i^2 = 0 at beta=(1,1,1), yet G(beta) = 7^2 - 11^2 = -72 != 0
    rv_iso1 = [[QI_ONE, QI_I, QI_ZERO] for _ in range(3)]
    require((QI_ONE * QI_ONE + QI_I * QI_I).is_zero(), '(QI_ONE * QI_ONE + QI_I * QI_I).is_zero()')
    require(eval_kappa_D_n3(rv_iso1, alpha_g, beta_g) == 4, 'eval_kappa_D_n3(rv_iso1, alpha_g, beta_g) == 4')

    print("CHECK_5_CLIFFORD_KERNEL_LAW_OK")
    print(f"  n=3 over Q(i): r=(1,2,3) -> kappa_D=({results[1]},{results[2]},{results[3]}); "
          f"Q(i) r=2 & genuinely isotropic r=1 both -> kappa_D=4")


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    ast_guard()
    check_1_sequences()
    check_2_apolar_and_controls()
    check_3_det4_proof_components()
    check_4_general_n_obstructions()
    check_5_clifford_kernel_law()
    print("DET_CHOW_RANK_ALL_EXACT_CHECKS_PASSED")


if __name__ == "__main__":
    main()
