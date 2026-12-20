#!/usr/bin/env python3
r"""Standalone exact algebraic verifier for:
  "Super-Exponential Border Chow Rank of Inversion-Weighted q-Permanents
   over Arbitrary Fields"

Pure Python standard library only (zero third-party packages, zero floating-point
arithmetic, zero `assert` statements; all checks use explicit RuntimeError guards
so execution is identical under `python -I -B -S` and `python -O -I -B -S`).

Verified groups:
  1. Grouped interlacing guard diagonalization over Z[q] (Theorem 1.2):
     full symbolic verification of (M_{I,J}(q) V)_{pi,rho} = delta_{pi,rho} (-1)^k q^{E(rho)} (q^2-1)^k
     for (g, L, n) in {(3, 1, 9), (2, 2, 10), (2, 2, 11), (2, 3, 14), (1, 4, 9)},
     reconstructing E(rho) directly from the closed formula, confirming all off-diagonal
     entries vanish identically in Z[q], and verifying exact polynomial equality against
     the raw matching sum at (2, 2, 10).
  2. Localized 3-spaced D^+/- micro-box diagonalization over Z[q] (Theorem 1.3(b)--(c))
     for k in {1, 2, 3, 4} (n in {3, 6, 9, 12}, up to 24x24), plus the generalized
     (q, t_i)-descent-weighted permanent diagonalization (including pure descent
     weights at q = 1) at n = 6, k = 2.
  3. Collapse at q in {0, +1, -1} (n in {3, 4, 5}, including q = 0 without invertible
     column scaling) and exact second-order dimensions (Proposition 1.4) for
     n in {3, 4, 5, 6}, verified directly from full permutation tables over
     Q, Q(zeta_3), F_4, and F_5.
  4. Complete 400-block symbolic Z[q] certificate proof of Proposition 1.5 (n = 6, k = 3):
     - Candidate ranks suggested via Q and F_4, then CERTIFIED unconditionally over Z[q]:
       every (r_Q + 1) minor vanishes identically in Z[q]; every block has a sign-monic
       r_2 x r_2 minor +/- q^a (q^2-1)^b summing to 656 (exact histogram 204/144/48/4);
       and the exact 4 drop blocks are explicitly verified to be {I_0, I_1} x {I_0, I_1}
       (I_0=(0,2,4), I_1=(1,3,5)) with exact Z[q]-determinants +2 q^18 (q^2-1)^6 (I=J)
       and +2 q^24 (q^2-1)^6 (I!=J) in lexicographic order, plus concrete field
       cross-checks over Q, Q(zeta_3), F_4, F_5, F_7, F_8, F_9.
  5. Exact integer finite-order thresholds from n = 3 through n = 560 (Corollary 1.6 & Remark 4.1):
     - Full 3-spaced bound B(n): minimal Glynn threshold n_0 = 97 (k=23 at n=96,97),
       minimal Ryser threshold n_Ryser = 100 (k=24), and analytic tail anchor at n = 560;
     - Single-block bound S(n): first crossing strictly at n = 420 (all 3 <= n <= 419
       fail), exact strict dips at (421, 422, 425), permanent exceedance from n = 426
       through n = 560, plus exact rational verification of T(n+3)/T(n) > 8 at the
       three base orders n in {426, 427, 428}.
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import math
import sys

sys.stdout.reconfigure(encoding="utf-8", newline="\n")


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def int_pow(base: int, exp: int) -> int:
    require(exp >= 0, f"negative exponent {exp}")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res *= b
        b *= b
        e >>= 1
    return res


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    require(b != 0, "division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


# ---------------------------------------------------------------------------
# Univariate polynomial arithmetic over Z[q]: dict[deg, coeff]
# ---------------------------------------------------------------------------
Poly = dict[int, int]


def poly_zero() -> Poly:
    return {}


def poly_monomial(deg: int, coeff: int = 1) -> Poly:
    return {} if coeff == 0 else {deg: coeff}


def poly_add(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for d, c in b.items():
        v = out.get(d, 0) + c
        if v == 0:
            out.pop(d, None)
        else:
            out[d] = v
    return out


def poly_sub(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for d, c in b.items():
        v = out.get(d, 0) - c
        if v == 0:
            out.pop(d, None)
        else:
            out[d] = v
    return out


def poly_mul(a: Poly, b: Poly) -> Poly:
    if not a or not b:
        return {}
    out: Poly = {}
    for d1, c1 in a.items():
        for d2, c2 in b.items():
            d = d1 + d2
            v = out.get(d, 0) + c1 * c2
            if v == 0:
                out.pop(d, None)
            else:
                out[d] = v
    return out


def poly_scale(a: Poly, s: int) -> Poly:
    if s == 0:
        return {}
    return {d: c * s for d, c in a.items()}


def poly_pow(base: Poly, exp: int) -> Poly:
    require(exp >= 0, "negative poly exponent")
    res: Poly = {0: 1}
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul(res, b)
        b = poly_mul(b, b)
        e >>= 1
    return res


def poly_det(mat: list[list[Poly]]) -> Poly:
    """Exact determinant over Z[q] via Leibniz expansion (sizes <= 6)."""
    m = len(mat)
    if m == 0:
        return {0: 1}
    if m == 1:
        return dict(mat[0][0])
    if m == 2:
        return poly_sub(poly_mul(mat[0][0], mat[1][1]), poly_mul(mat[0][1], mat[1][0]))
    total: Poly = {}
    for perm in itertools.permutations(range(m)):
        prod: Poly = {0: 1}
        zero_flag = False
        for r in range(m):
            entry = mat[r][perm[r]]
            if not entry:
                zero_flag = True
                break
            prod = poly_mul(prod, entry)
        if zero_flag:
            continue
        sgn = perm_sign(perm)
        total = poly_add(total, prod) if sgn == 1 else poly_sub(total, prod)
    return total


def poly_is_monic_q_q2m1(p: Poly) -> tuple[bool, int, int, int]:
    """Check whether p == sign * q^a * (q^2 - 1)^b (sign in {+1,-1}, a,b >= 0)."""
    if not p:
        return (False, 0, 0, 0)
    a = min(p.keys())
    shifted = {d - a: c for d, c in p.items()}
    max_d = max(shifted.keys())
    if max_d % 2 != 0:
        return (False, 0, 0, 0)
    b = max_d // 2
    lead = shifted[max_d]
    if lead not in (1, -1):
        return (False, 0, 0, 0)
    target = poly_scale(poly_pow({0: -1, 2: 1}, b), lead)
    return (shifted == target, lead, a, b)


def perm_sign(p: tuple[int, ...]) -> int:
    inv = 0
    m = len(p)
    for i in range(m):
        for j in range(i + 1, m):
            if p[i] > p[j]:
                inv += 1
    return -1 if (inv & 1) else 1


def perm_inv(p: tuple[int, ...]) -> int:
    inv = 0
    m = len(p)
    for i in range(m):
        for j in range(i + 1, m):
            if p[i] > p[j]:
                inv += 1
    return inv


def cinv(pi: list[tuple[int, int]], tau: list[tuple[int, int]]) -> int:
    cnt = 0
    for i, j in pi:
        for r, c in tau:
            if (i < r and j > c) or (i > r and j < c):
                cnt += 1
    return cnt


# ---------------------------------------------------------------------------
# Exact field arithmetic (Q, Q(zeta_3), F_4, F_5, F_7, F_8, F_9)
# ---------------------------------------------------------------------------
class FieldOps:
    def zero(self):
        raise NotImplementedError

    def one(self):
        raise NotImplementedError

    def add(self, a, b):
        raise NotImplementedError

    def sub(self, a, b):
        raise NotImplementedError

    def mul(self, a, b):
        raise NotImplementedError

    def inv(self, a):
        raise NotImplementedError

    def is_zero(self, a) -> bool:
        return a == self.zero()

    def pow(self, a, e: int):
        require(e >= 0, "negative field exponent")
        res = self.one()
        base = a
        n = e
        while n > 0:
            if n & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            n >>= 1
        return res


class QField(FieldOps):
    def zero(self):
        return Fraction(0, 1)

    def one(self):
        return Fraction(1, 1)

    def add(self, a, b):
        return a + b

    def sub(self, a, b):
        return a - b

    def mul(self, a, b):
        return a * b

    def inv(self, a):
        require(a != 0, "zero inverse in Q")
        return Fraction(a.denominator, a.numerator)


class PrimeField(FieldOps):
    def __init__(self, p: int):
        self.p = p

    def zero(self):
        return 0

    def one(self):
        return 1

    def add(self, a, b):
        return (a + b) % self.p

    def sub(self, a, b):
        return (a - b) % self.p

    def mul(self, a, b):
        return (a * b) % self.p

    def inv(self, a):
        require(a % self.p != 0, "zero inverse in F_p")
        return pow(a, self.p - 2, self.p)


class F4Field(FieldOps):
    """F_4 = F_2[w] / (w^2 + w + 1); elements as ints 0..3."""
    def zero(self):
        return 0

    def one(self):
        return 1

    def add(self, a, b):
        return a ^ b

    def sub(self, a, b):
        return a ^ b

    def mul(self, a, b):
        res = 0
        x, y = a, b
        for _ in range(2):
            if y & 1:
                res ^= x
            hi = x & 2
            x = (x << 1) & 3
            if hi:
                x ^= 3
            y >>= 1
        return res

    def inv(self, a):
        require(a != 0, "zero inverse in F_4")
        return self.mul(a, a)


class F8Field(FieldOps):
    """F_8 = F_2[t] / (t^3 + t + 1); elements as ints 0..7."""
    def zero(self):
        return 0

    def one(self):
        return 1

    def add(self, a, b):
        return a ^ b

    def sub(self, a, b):
        return a ^ b

    def mul(self, a, b):
        res = 0
        x, y = a, b
        for _ in range(3):
            if y & 1:
                res ^= x
            hi = x & 4
            x = (x << 1) & 7
            if hi:
                x ^= 3
            y >>= 1
        return res

    def inv(self, a):
        require(a != 0, "zero inverse in F_8")
        return self.pow(a, 6)


class F9Field(FieldOps):
    """F_9 = F_3[i] / (i^2 + 1); elements as (a, b) mod 3."""
    def zero(self):
        return (0, 0)

    def one(self):
        return (1, 0)

    def add(self, x, y):
        return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)

    def sub(self, x, y):
        return ((x[0] - y[0]) % 3, (x[1] - y[1]) % 3)

    def mul(self, x, y):
        return ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)

    def inv(self, x):
        norm = (x[0] * x[0] + x[1] * x[1]) % 3
        require(norm != 0, "zero inverse in F_9")
        ni = 1 if norm == 1 else 2
        return ((x[0] * ni) % 3, ((-x[1]) * ni) % 3)


class QZeta3Field(FieldOps):
    """Q(zeta_3) = Q[w] / (w^2 + w + 1); elements as (Fraction, Fraction)."""
    def zero(self):
        return (Fraction(0, 1), Fraction(0, 1))

    def one(self):
        return (Fraction(1, 1), Fraction(0, 1))

    def add(self, x, y):
        return (x[0] + y[0], x[1] + y[1])

    def sub(self, x, y):
        return (x[0] - y[0], x[1] - y[1])

    def mul(self, x, y):
        a, b = x
        c, d = y
        return (a * c - b * d, a * d + b * c - b * d)

    def inv(self, x):
        a, b = x
        norm = a * a - a * b + b * b
        require(norm != 0, "zero inverse in Q(zeta_3)")
        return (frac_div(a - b, norm), frac_div(-b, norm))


def matrix_rank(mat: list[list], F: FieldOps) -> int:
    if not mat or not mat[0]:
        return 0
    rows = [list(r) for r in mat]
    nrows, ncols = len(rows), len(rows[0])
    rank = 0
    for c in range(ncols):
        piv = None
        for r in range(rank, nrows):
            if not F.is_zero(rows[r][c]):
                piv = r
                break
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv_p = F.inv(rows[rank][c])
        for j in range(c, ncols):
            rows[rank][j] = F.mul(rows[rank][j], inv_p)
        for r in range(nrows):
            if r != rank and not F.is_zero(rows[r][c]):
                fac = rows[r][c]
                for j in range(c, ncols):
                    rows[r][j] = F.sub(rows[r][j], F.mul(fac, rows[rank][j]))
        rank += 1
        if rank == nrows:
            break
    return rank


# ---------------------------------------------------------------------------
# Check 1: Grouped interlacing guard diagonalization over Z[q] (Theorem 1.2)
# ---------------------------------------------------------------------------
def check_1_grouped_interlacing_z_q() -> None:
    configs = [(3, 1, 9), (2, 2, 10), (2, 2, 11), (2, 3, 14), (1, 4, 9)]
    for g, L, n in configs:
        k = g * L
        require(n >= g * (2 * L + 1), "invalid grouped config")
        # Build guard rows and center rows
        groups_center: list[list[int]] = []
        groups_guard: list[list[int]] = []
        for a in range(g):
            base = a * (2 * L + 1)
            groups_guard.append([base + 2 * t for t in range(L + 1)])
            groups_center.append([base + 2 * t + 1 for t in range(L)])
        I_rows = [r for grp in groups_center for r in grp]
        J_cols = [2 * s + 1 for s in range(k)]
        all_guard_rows = set(r for grp in groups_guard for r in grp)
        I_set = set(I_rows)
        I_rem = [r for r in range(n) if r not in I_set and r not in all_guard_rows]
        J_rem = list(range(2 * k + g, n))
        require(len(I_rem) == len(J_rem), "remainder size mismatch")
        tau0 = list(zip(I_rem, J_rem))

        # Generate all group-increasing partitions of J_cols into g groups of size L
        def gen_partitions(rem: list[int], num_groups: int) -> list[tuple[tuple[int, ...], ...]]:
            if num_groups == 1:
                return [(tuple(rem),)]
            out = []
            for comb in itertools.combinations(rem, L):
                c_set = set(comb)
                rest = [x for x in rem if x not in c_set]
                for tail in gen_partitions(rest, num_groups - 1):
                    out.append((comb,) + tail)
            return out

        parts = gen_partitions(J_cols, g)
        expected_size = math.factorial(k) // int_pow(math.factorial(L), g)
        require(len(parts) == expected_size, f"partition count mismatch {len(parts)} != {expected_size}")

        # Build exact (pi, rho) entry of M_{I,J}(q) V directly via group determinants
        # (and for (2,2,10), cross-check full polynomial equality against the raw matching sum)
        sign_expected = -1 if (k & 1) else 1
        q2m1_k = poly_scale(poly_pow({0: -1, 2: 1}, k), sign_expected)
        diag_polys: dict[tuple[int, int], Poly] = {}
        for pi_idx, pi_part in enumerate(parts):
            pi_match = []
            for a in range(g):
                for t in range(L):
                    pi_match.append((groups_center[a][t], pi_part[a][t]))
            for rho_idx, rho_part in enumerate(parts):
                # Product of group determinants * q^{cinv(pi, tau0)}
                prod_val: Poly = poly_monomial(cinv(pi_match, tau0), 1)
                for a in range(g):
                    guard_cols = [z - 1 for z in rho_part[a]] + [2 * k + a]
                    A_mat = [
                        [poly_monomial(cinv(pi_match, [(r_t, c)]), 1) for c in guard_cols]
                        for r_t in groups_guard[a]
                    ]
                    det_a = poly_det(A_mat)
                    prod_val = poly_mul(prod_val, det_a)
                    if not prod_val:
                        break
                if pi_idx != rho_idx:
                    require(prod_val == {}, f"off-diagonal nonzero at {(g,L,n)} ({pi_idx},{rho_idx})")
                else:
                    # Reconstruct E(rho) directly from Theorem 1.2 proof formula:
                    # E(rho) = cinv(rho, tau0) + sum_a (d_{a,0} + sum_{t=1}^L (d_{a,t} - 1))
                    e_formula = cinv(pi_match, tau0)
                    for a in range(g):
                        guard_cols = [z - 1 for z in rho_part[a]] + [2 * k + a]
                        d_a0 = cinv(pi_match, [(groups_guard[a][0], guard_cols[0])])
                        e_formula += d_a0
                        for t in range(1, L + 1):
                            d_at = cinv(pi_match, [(groups_guard[a][t - 1], guard_cols[t])])
                            require(d_at >= 1, f"d_at < 1 at {(g,L,n)} a={a} t={t}")
                            e_formula += d_at - 1
                    ok, sgn, a_exp, b_exp = poly_is_monic_q_q2m1(prod_val)
                    require(ok and sgn == sign_expected and b_exp == k and a_exp == e_formula and a_exp >= 0,
                            f"diagonal mismatch at {(g,L,n)} idx={pi_idx}: exp={a_exp} vs formula={e_formula}")
                    require(prod_val == poly_mul(poly_monomial(e_formula, 1), q2m1_k), "exact diag check failed")
                if (g, L, n) == (2, 2, 10):
                    diag_polys[(pi_idx, rho_idx)] = prod_val

        # Raw column-sum cross-check on (g,L,n) = (2, 2, 10) (exact polynomial equality for all 36 pairs)
        if (g, L, n) == (2, 2, 10):
            for pi_idx, pi_part in enumerate(parts):
                pi_match = [(groups_center[a][t], pi_part[a][t]) for a in range(g) for t in range(L)]
                for rho_idx, rho_part in enumerate(parts):
                    c0 = [z - 1 for z in rho_part[0]] + [2 * k]
                    c1 = [z - 1 for z in rho_part[1]] + [2 * k + 1]
                    raw_sum: Poly = {}
                    for p0 in itertools.permutations(range(L + 1)):
                        s0 = perm_sign(p0)
                        m0 = [(groups_guard[0][t], c0[p0[t]]) for t in range(L + 1)]
                        for p1 in itertools.permutations(range(L + 1)):
                            s1 = perm_sign(p1)
                            m1 = [(groups_guard[1][t], c1[p1[t]]) for t in range(L + 1)]
                            e_val = cinv(pi_match, tau0 + m0 + m1)
                            raw_sum = poly_add(raw_sum, poly_monomial(e_val, s0 * s1))
                    require(raw_sum == diag_polys[(pi_idx, rho_idx)],
                            f"raw sum != det product at (2,2,10) ({pi_idx},{rho_idx})")

    print("CHECK_1_GROUPED_INTERLACING_Z_Q (configs=(3,1,9),(2,2,10),(2,2,11),(2,3,14),(1,4,9) + raw_sum): PASS")


# ---------------------------------------------------------------------------
# Check 2: 3-spaced D^+/- micro-box diagonalization & (q, t_i) descent family
# ---------------------------------------------------------------------------
def check_2_microbox_and_descent_family() -> None:
    # 2a. Standard D^+/- micro-box over Z[q] for k = 1, 2, 3, 4 (n = 3k)
    for k in (1, 2, 3, 4):
        n = 3 * k
        I_sub = [3 * a + 1 for a in range(k)]
        J_sub = [3 * b + 1 for b in range(k)]
        perms_k = list(itertools.permutations(range(k)))
        q2m1_k = poly_pow({0: -1, 2: 1}, k)
        for pi in perms_k:
            pi_m = [(I_sub[a], J_sub[pi[a]]) for a in range(k)]
            for rho in perms_k:
                acc: Poly = {}
                for eps in itertools.product((1, -1), repeat=k):
                    tau = []
                    sgn = 1
                    for a in range(k):
                        ia = I_sub[a]
                        jb = J_sub[rho[a]]
                        if eps[a] == 1:
                            tau.append((ia - 1, jb + 1))
                            tau.append((ia + 1, jb - 1))
                        else:
                            tau.append((ia - 1, jb - 1))
                            tau.append((ia + 1, jb + 1))
                            sgn = -sgn
                    acc = poly_add(acc, poly_monomial(cinv(pi_m, tau), sgn))
                if pi != rho:
                    require(acc == {}, f"D^+/- off-diagonal nonzero at k={k}")
                else:
                    tau_minus = []
                    for a in range(k):
                        ia, jb = I_sub[a], J_sub[rho[a]]
                        tau_minus.extend([(ia - 1, jb - 1), (ia + 1, jb + 1)])
                    c0 = cinv(pi_m, tau_minus)
                    require(acc == poly_mul(poly_monomial(c0, 1), q2m1_k), f"D^+/- diagonal mismatch at k={k}")

    # 2b. Generalized (q, t_0..t_{n-2}) descent-weighted permanent at n = 6, k = 2
    # Work symbolically in Z[q, t_0, t_1, t_2, t_3, t_4] represented as dict[tuple_exps, int]
    # Variables: 0 -> q, 1..5 -> t_0..t_4
    n = 6
    I_sub = [1, 4]
    J_sub = [1, 4]

    def mpoly_add(a: dict[tuple[int, ...], int], b: dict[tuple[int, ...], int]) -> dict[tuple[int, ...], int]:
        out = dict(a)
        for m, c in b.items():
            v = out.get(m, 0) + c
            if v == 0:
                out.pop(m, None)
            else:
                out[m] = v
        return out

    def mpoly_mul(a: dict[tuple[int, ...], int], b: dict[tuple[int, ...], int]) -> dict[tuple[int, ...], int]:
        out: dict[tuple[int, ...], int] = {}
        for m1, c1 in a.items():
            for m2, c2 in b.items():
                m = tuple(m1[idx] + m2[idx] for idx in range(6))
                v = out.get(m, 0) + c1 * c2
                if v == 0:
                    out.pop(m, None)
                else:
                    out[m] = v
        return out

    def full_perm_exps(pi_m: list[tuple[int, int]], tau_m: list[tuple[int, int]]) -> tuple[int, ...]:
        # Build full sigma in S_6; return exponents of q^{inv(sigma) - inv(tau)} * prod_{r in Des(sigma)} t_r
        # Note: inv(sigma) - inv(tau) = inv(pi) + cinv(pi, tau) >= 0!
        sigma = [0] * n
        for r, c in pi_m + tau_m:
            sigma[r] = c
        q_exp = perm_inv(tuple(sigma)) - perm_inv(tuple(c for _, c in sorted(tau_m)))
        exps = [q_exp, 0, 0, 0, 0, 0]
        for r in range(n - 1):
            if sigma[r] > sigma[r + 1]:
                exps[1 + r] = 1
        return tuple(exps)

    perms2 = list(itertools.permutations(range(2)))
    # Expected factors for box 0 (i_0=1 -> t_0, t_1) and box 1 (i_1=4 -> t_3, t_4):
    # (q^2 t_0 t_1 - 1) * (q^2 t_3 t_4 - 1)
    f0 = {(2, 1, 1, 0, 0, 0): 1, (0, 0, 0, 0, 0, 0): -1}
    f1 = {(2, 0, 0, 0, 1, 1): 1, (0, 0, 0, 0, 0, 0): -1}
    expected_factor = mpoly_mul(f0, f1)
    for pi in perms2:
        pi_m = [(I_sub[a], J_sub[pi[a]]) for a in range(2)]
        for rho in perms2:
            acc_m: dict[tuple[int, ...], int] = {}
            for eps in itertools.product((1, -1), repeat=2):
                tau = []
                sgn = 1
                for a in range(2):
                    ia, jb = I_sub[a], J_sub[rho[a]]
                    if eps[a] == 1:
                        tau.extend([(ia - 1, jb + 1), (ia + 1, jb - 1)])
                    else:
                        tau.extend([(ia - 1, jb - 1), (ia + 1, jb + 1)])
                        sgn = -sgn
                ex = full_perm_exps(pi_m, tau)
                acc_m = mpoly_add(acc_m, {ex: sgn})
            if pi != rho:
                require(acc_m == {}, "descent-weighted off-diagonal nonzero")
            else:
                tau_minus = []
                for a in range(2):
                    ia, jb = I_sub[a], J_sub[rho[a]]
                    tau_minus.extend([(ia - 1, jb - 1), (ia + 1, jb + 1)])
                base_ex = full_perm_exps(pi_m, tau_minus)
                require(acc_m == mpoly_mul({base_ex: 1}, expected_factor), "descent-weighted diagonal mismatch")

    print("CHECK_2_MICROBOX_AND_DESCENT_FAMILY (D^+/- k=1..4 up to 24x24 + (q,t_i) descent n=6,k=2): PASS")


# ---------------------------------------------------------------------------
# Check 3: Raw-derivative exact dimensions for n = 3..6 (including q = 0, +/-1)
# ---------------------------------------------------------------------------
def raw_dim_partial_k(n: int, k: int, F: FieldOps, q_val) -> int:
    """Compute dim_K partial^k P_n^{(q)} directly from raw permutation coefficients (valid even for q=0)."""
    total = 0
    for I_sub in itertools.combinations(range(n), k):
        Ic = tuple(r for r in range(n) if r not in I_sub)
        for J_sub in itertools.combinations(range(n), k):
            Jc = tuple(c for c in range(n) if c not in J_sub)
            rows_p = list(itertools.permutations(J_sub))
            cols_t = list(itertools.permutations(Jc))
            mat = []
            for p_cols in rows_p:
                row = []
                for t_cols in cols_t:
                    sigma = [0] * n
                    for idx, r in enumerate(I_sub):
                        sigma[r] = p_cols[idx]
                    for idx, r in enumerate(Ic):
                        sigma[r] = t_cols[idx]
                    e = perm_inv(tuple(sigma))
                    # Convention 0^0 = 1
                    row.append(F.one() if e == 0 else (F.zero() if F.is_zero(q_val) else F.pow(q_val, e)))
                mat.append(row)
            total += matrix_rank(mat, F)
    return total


def check_3_collapse_and_k2_exact() -> None:
    QF = QField()
    F4 = F4Field()
    F5 = PrimeField(5)
    QZ3 = QZeta3Field()

    # Check q = 0, +1, -1 directly from raw derivatives across Q, F_4, F_5 for n = 3, 4, 5
    for n in (3, 4, 5):
        for k in range(n + 1):
            c_nk = math.comb(n, k)
            require(raw_dim_partial_k(n, k, QF, QF.zero()) == c_nk, f"q=0 Q mismatch n={n},k={k}")
            require(raw_dim_partial_k(n, k, F4, F4.zero()) == c_nk, f"q=0 F4 mismatch n={n},k={k}")
            require(raw_dim_partial_k(n, k, QF, QF.one()) == c_nk * c_nk, f"q=+1 Q mismatch n={n},k={k}")
            require(raw_dim_partial_k(n, k, QF, Fraction(-1, 1)) == c_nk * c_nk, f"q=-1 Q mismatch n={n},k={k}")
            require(raw_dim_partial_k(n, k, F4, F4.one()) == c_nk * c_nk, f"q=1 F4 mismatch n={n},k={k}")
            require(raw_dim_partial_k(n, k, F5, 4) == c_nk * c_nk, f"q=-1 F5 mismatch n={n},k={k}")

    # Check k = 2 exact formula binom(n,2)^2 + (binom(n,2) - n)^2 for n = 3, 4, 5, 6
    nondeg_tests = [
        ("Q(q=2)", QF, Fraction(2, 1)),
        ("Q(zeta_3)", QZ3, (Fraction(0, 1), Fraction(1, 1))),
        ("F_4(w)", F4, 2),
        ("F_5(2)", F5, 2),
    ]
    for n in (3, 4, 5, 6):
        c2 = math.comb(n, 2)
        expected = c2 * c2 + (c2 - n) * (c2 - n)
        for label, F, qv in nondeg_tests:
            got = raw_dim_partial_k(n, 2, F, qv)
            require(got == expected, f"k=2 mismatch at n={n} over {label}: {got} != {expected}")

    print("CHECK_3_COLLAPSE_AND_K2_EXACT (q=0,+1,-1 raw derivs n=3..5; k=2 n=3..6 over Q,Q(zeta_3),F_4,F_5): PASS")


# ---------------------------------------------------------------------------
# Check 4: Complete 400-block symbolic Z[q] proof of Proposition 1.5 (n=6, k=3)
# ---------------------------------------------------------------------------
def build_block_exponents(n: int, I_sub: tuple[int, ...], J_sub: tuple[int, ...]) -> list[list[int]]:
    Ic = tuple(r for r in range(n) if r not in I_sub)
    Jc = tuple(c for c in range(n) if c not in J_sub)
    rows_p = [list(zip(I_sub, p)) for p in itertools.permutations(J_sub)]
    cols_t = [list(zip(Ic, t)) for t in itertools.permutations(Jc)]
    return [[cinv(pi, tau) for tau in cols_t] for pi in rows_p]


def check_4_n6_symbolic_400_blocks() -> None:
    QF = QField()
    F4 = F4Field()
    F5 = PrimeField(5)
    F7 = PrimeField(7)
    F8 = F8Field()
    F9 = F9Field()
    QZ3 = QZeta3Field()

    n, k = 6, 3
    subsets = list(itertools.combinations(range(n), k))
    require(len(subsets) == 20, "C(6,3) != 20")

    sum_rQ = 0
    sum_r2 = 0
    hist_Q: dict[int, int] = {}
    hist_2: dict[int, int] = {}
    drop_blocks: list[tuple[tuple[int, ...], tuple[int, ...], int, int]] = []
    # Also accumulate concrete-field cross-check totals across all 400 blocks
    field_specs = [
        ("Q(q=3)", QF, Fraction(3, 1), 660),
        ("Q(zeta_3)", QZ3, (Fraction(0, 1), Fraction(1, 1)), 660),
        ("F_4(w)", F4, 2, 656),
        ("F_5(2)", F5, 2, 660),
        ("F_7(3)", F7, 3, 660),
        ("F_8(t)", F8, 2, 656),
        ("F_9(i)", F9, (0, 1), 660),
    ]
    field_totals = [0] * len(field_specs)

    for I_sub in subsets:
        for J_sub in subsets:
            exps = build_block_exponents(n, I_sub, J_sub)
            poly_mat = [[poly_monomial(e, 1) for e in row] for row in exps]

            # Step A: candidate ranks suggested by Q(q=3) and F_4(w)
            mat_Q = [[Fraction(int_pow(3, e), 1) for e in row] for row in exps]
            mat_F4 = [[F4.pow(2, e) for e in row] for row in exps]
            rQ = matrix_rank(mat_Q, QF)
            r2 = matrix_rank(mat_F4, F4)

            # Step B: UNCONDITIONAL Z[q] certification of upper bound <= rQ
            if rQ < 6:
                for r_idx in itertools.combinations(range(6), rQ + 1):
                    for c_idx in itertools.combinations(range(6), rQ + 1):
                        sub = [[poly_mat[r][c] for c in c_idx] for r in r_idx]
                        require(poly_det(sub) == {}, f"nonzero (rQ+1) minor at {(I_sub, J_sub)}")

            # Step C: UNCONDITIONAL Z[q] certification of sign-monic r2 x r2 minor +/- q^a (q^2-1)^b
            found_monic = False
            for r_idx in itertools.combinations(range(6), r2):
                if found_monic:
                    break
                for c_idx in itertools.combinations(range(6), r2):
                    sub = [[poly_mat[r][c] for c in c_idx] for r in r_idx]
                    det_p = poly_det(sub)
                    ok, _, _, _ = poly_is_monic_q_q2m1(det_p)
                    if ok:
                        found_monic = True
                        break
            require(found_monic, f"no sign-monic r2 minor at {(I_sub, J_sub)}")

            # Step D: For r2 < rQ, certify exact 6x6 Z[q] determinant = +2 q^a (q^2-1)^6
            if r2 < rQ:
                require(rQ == 6 and r2 == 5, f"unexpected drop ranks {(rQ, r2)}")
                det6 = poly_det(poly_mat)
                min_deg = min(det6.keys())
                lead_c = det6[max(det6.keys())]
                require(lead_c == 2, f"expected +2 leading coeff, got {lead_c}")
                target6 = poly_scale(poly_mul(poly_monomial(min_deg, 1), poly_pow({0: -1, 2: 1}, 6)), 2)
                require(det6 == target6, f"6x6 Z[q] det mismatch at {(I_sub, J_sub)}: {det6}")
                drop_blocks.append((I_sub, J_sub, lead_c, min_deg))

            sum_rQ += rQ
            sum_r2 += r2
            hist_Q[rQ] = hist_Q.get(rQ, 0) + 1
            hist_2[r2] = hist_2.get(r2, 0) + 1

            for f_idx, (_, F, qv, _) in enumerate(field_specs):
                f_mat = [[F.pow(qv, e) for e in row] for row in exps]
                field_totals[f_idx] += matrix_rank(f_mat, F)

    require(sum_rQ == 660 and sum_r2 == 656, f"unexpected sums {(sum_rQ, sum_r2)}")
    require(hist_Q == {1: 204, 2: 144, 3: 48, 6: 4}, f"unexpected char!=2 histogram: {hist_Q}")
    require(hist_2 == {1: 204, 2: 144, 3: 48, 5: 4}, f"unexpected char=2 histogram: {hist_2}")
    expected_drops = [
        ((0, 2, 4), (0, 2, 4), 2, 18),
        ((0, 2, 4), (1, 3, 5), 2, 24),
        ((1, 3, 5), (0, 2, 4), 2, 24),
        ((1, 3, 5), (1, 3, 5), 2, 18),
    ]
    require(drop_blocks == expected_drops, f"drop blocks mismatch: {drop_blocks}")
    for f_idx, (label, _, _, exp_tot) in enumerate(field_specs):
        require(field_totals[f_idx] == exp_tot, f"field {label} total {field_totals[f_idx]} != {exp_tot}")

    print("CHECK_4_N6_SYMBOLIC_400_BLOCKS (Z[q] certified: char!=2=660, char=2=656, 4 exact drop blocks, 7 fields): PASS")


# ---------------------------------------------------------------------------
# Check 5: Exact integer thresholds from n = 3 through n = 560 + analytic ratios
# ---------------------------------------------------------------------------
def full_3spaced_bound(n: int) -> tuple[int, int]:
    best = 0
    best_k = 0
    for k in range(1, n // 3 + 1):
        c_nk = math.comb(n, k)
        c_3 = math.comb(n - 2 * k, k)
        num = c_3 * c_3 * math.factorial(k) + c_nk * c_nk - c_3 * c_3
        val = (num + c_nk - 1) // c_nk
        if val > best:
            best = val
            best_k = k
    return best, best_k


def single_block_bound(n: int) -> tuple[int, int]:
    best = 0
    best_k = 0
    for k in range(1, n // 3 + 1):
        c_nk = math.comb(n, k)
        fk = math.factorial(k)
        val = (fk + c_nk - 1) // c_nk
        if val > best:
            best = val
            best_k = k
    return best, best_k


def check_5_thresholds_and_analytic_anchors() -> None:
    # Full 3-spaced bound B(n) scanned from n = 3 through n = 560
    first_glynn = None
    first_ryser = None
    for n in range(3, 561):
        bn, bk = full_3spaced_bound(n)
        if bn > (1 << (n - 1)) and first_glynn is None:
            first_glynn = (n, bk)
        if bn > ((1 << n) - 1) and first_ryser is None:
            first_ryser = (n, bk)
        if n == 96:
            require(bn < (1 << 95) and bk == 23, f"n=96 mismatch: {(bn, bk)}")
        if n >= 97:
            require(bn > (1 << (n - 1)), f"B({n}) <= 2^{n-1}")
        if n == 99:
            require(bn <= ((1 << 99) - 1), "B(99) > 2^99 - 1")
        if n >= 100:
            require(bn > ((1 << n) - 1), f"B({n}) <= 2^{n} - 1")

    require(first_glynn == (97, 23), f"unexpected first Glynn crossing: {first_glynn}")
    require(first_ryser == (100, 24), f"unexpected first Ryser crossing: {first_ryser}")

    # Single-block bound S(n) scanned completely from n = 3 through n = 560
    first_single = None
    dips_after_420 = []
    for n in range(3, 561):
        sn, _ = single_block_bound(n)
        if sn > (1 << (n - 1)):
            if first_single is None:
                first_single = n
        else:
            if n >= 420:
                require(sn < (1 << (n - 1)), f"dip at n={n} not strictly below 2^{n-1}: {sn}")
                dips_after_420.append(n)
    require(first_single == 420, f"unexpected single-block first cross: {first_single}")
    require(dips_after_420 == [421, 422, 425], f"unexpected dips after 420: {dips_after_420}")

    # Analytic 3-step ratio for T(n) = k! / C(n, k) with k = floor(n/3):
    # T(n+3)/T(n) = (k+1)^2 (n+2-k)(n+1-k) / ((n+3)(n+2)(n+1)) > 8 for all n >= 426
    # Verify exact rational inequality at n = 426, 427, 428 and check T(n) > 2^{n-1} at 426, 427, 428
    for n in (426, 427, 428):
        k = n // 3
        require(math.factorial(k) > math.comb(n, k) * (1 << (n - 1)), f"T({n}) <= 2^{n-1}")
        ratio = Fraction((k + 1) * (k + 1) * (n + 2 - k) * (n + 1 - k), (n + 3) * (n + 2) * (n + 1))
        require(ratio > 8, f"T({n+3})/T({n}) <= 8: {ratio}")
    # Also verify exact rational anchor for the n >= 560 tail of B(n) & S(n):
    # 16 * (560 - 2)^2 / (1089 * 560) > 8 * (1 + 2/186)
    lhs_560 = Fraction(16 * 558 * 558, 1089 * 560)
    rhs_560 = Fraction(8 * 188, 186)
    require(lhs_560 > rhs_560, f"n=560 anchor failed: {lhs_560} <= {rhs_560}")

    print("CHECK_5_THRESHOLDS_AND_ANCHORS (n=3..560: B_n0=97(k=23), Ryser=100(k=24), S_first=420, dips=(421,422,425), S_perm=426): PASS")


def main() -> None:
    check_1_grouped_interlacing_z_q()
    check_2_microbox_and_descent_family()
    check_3_collapse_and_k2_exact()
    check_4_n6_symbolic_400_blocks()
    check_5_thresholds_and_analytic_anchors()
    print("ALL_CHECKS_PASSED: TRUE")


if __name__ == "__main__":
    main()
