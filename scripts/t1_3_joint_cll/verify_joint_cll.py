#!/usr/bin/env python3
r"""Standalone exact algebraic verifier for:
  "A Sharp Joint Carlen--Lieb--Loss Inequality for the Permanent and
   Determinant of Complex Matrices"

Pure Python standard library only (zero third-party packages, zero floating-point
arithmetic, zero `assert` statements; all checks use explicit RuntimeError guards
so execution is identical under `python -I -B -S` and `python -O -I -B -S`).

Verified groups:
  1. Exact rational two-regime margins delta_1, delta_2 > 0 for 4 <= n <= 10,
     symbolic polynomial identity E_m(r) = sum C(m,k) (!k) r^k (1 <= m <= 10),
     and exact rational anchors for the n >= 11 analytic closure.
  2. Exact symbolic identities in Q[x, xbar] (real/complex bivariate monomials)
     for n = 2, 3, 4:
       - Raising/lowering commutation identity ||M_z f||^2 - ||D_z f||^2 = B - 2 T_0
       - All-n elementary Hermitian SOS for ordinary Carlen--Lieb--Loss
       - Exterior-algebra Lagrange Hermitian SOS for Hadamard's inequality
       - All-n partial joint Hermitian SOS (sharp at n = 3 with coefficient 1/3)
       - Exact n = 2 identity ||R_1||^2 ||R_2||^2 - |perm_2(X)|^2 = |x11*x21bar - x12*x22bar|^2
  3. Exact n = 3 compact 5x5 Hermitian Gram certificate Q:
       - Exact characteristic polynomial det(lambda I - Q) = lambda(lambda-3)(lambda-5)^2(lambda-15)
       - Full symbolic zero-residual identity in Z[x, xbar] for
         12 prod ||R_i||^2 - 9 |perm_3(X)|^2 - 3 |det_3(X)|^2 = sum_{r,a} m_{r,a}^* Q m_{r,a}
  4. Exact n = 4 real sharp joint SOS certificate (29 rational orbit parameters):
       - Rebuilds the 40x40 weight-0 and 32x32 weight-2 G-invariant Gram blocks
       - Verifies exact row-sum zero condition Q * 1 = 0
       - Exact Fraction LDL^T on leading (39x39) and (31x31) submatrices (all pivots > 0)
       - Full symbolic degree-8 expansion across all 7 nonzero blocks against
         (9/4) prod ||R_i||^2 - perm_4(X)^2 - (5/4) det_4(X)^2 (zero residual)
  5. Exact integer/Gaussian-integer counterexamples & stress checks:
       - Counterexample refuting the naive affine Gram-permanent bridge at n = 3
       - Orthogonal non-monomial strict-gap witness (strictly positive defect)
       - Deterministic Gaussian-integer family checks at n = 3, 4, 5 (0 violations;
         exact equality on monomial and rank-1 constant-modulus complex matrices)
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


def frac_pow(base: Fraction, exp: int) -> Fraction:
    require(exp >= 0, f"negative exponent {exp}")
    res = Fraction(1, 1)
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
# Sparse polynomial algebra over Q in arbitrary variables
# ---------------------------------------------------------------------------
Poly = dict[tuple[tuple[int, int], ...], Fraction]


def p_zero() -> Poly:
    return {}


def p_const(c: int | Fraction) -> Poly:
    fc = Fraction(c)
    return {} if fc == 0 else {(): fc}


def p_var(idx: int) -> Poly:
    return {((idx, 1),): Fraction(1, 1)}


def p_add(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for m, c in b.items():
        v = out.get(m, Fraction(0, 1)) + c
        if v == 0:
            out.pop(m, None)
        else:
            out[m] = v
    return out


def p_sub(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for m, c in b.items():
        v = out.get(m, Fraction(0, 1)) - c
        if v == 0:
            out.pop(m, None)
        else:
            out[m] = v
    return out


def p_scale(a: Poly, s: int | Fraction) -> Poly:
    fs = Fraction(s)
    if fs == 0:
        return {}
    return {m: c * fs for m, c in a.items()}


def _mul_mon(m1: tuple[tuple[int, int], ...], m2: tuple[tuple[int, int], ...]) -> tuple[tuple[int, int], ...]:
    if not m1:
        return m2
    if not m2:
        return m1
    i = 0
    j = 0
    n1 = len(m1)
    n2 = len(m2)
    out: list[tuple[int, int]] = []
    while i < n1 and j < n2:
        k1, e1 = m1[i]
        k2, e2 = m2[j]
        if k1 == k2:
            out.append((k1, e1 + e2))
            i += 1
            j += 1
        elif k1 < k2:
            out.append((k1, e1))
            i += 1
        else:
            out.append((k2, e2))
            j += 1
    while i < n1:
        out.append(m1[i])
        i += 1
    while j < n2:
        out.append(m2[j])
        j += 1
    return tuple(out)


def p_mul(a: Poly, b: Poly) -> Poly:
    if not a or not b:
        return {}
    out: Poly = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = _mul_mon(m1, m2)
            v = out.get(m, Fraction(0, 1)) + c1 * c2
            if v == 0:
                out.pop(m, None)
            else:
                out[m] = v
    return out


def p_conj_vars(a: Poly, n2: int) -> Poly:
    """Complex conjugation swapping variable idx <-> idx + n2 (for real coefficients)."""
    out: Poly = {}
    for m, c in a.items():
        new_m = tuple(sorted(((idx + n2 if idx < n2 else idx - n2), e) for idx, e in m))
        out[new_m] = c
    return out


def p_norm2(a: Poly, n2: int) -> Poly:
    """Return |a|^2 = a * conj(a) in Q[x, xbar]."""
    return p_mul(a, p_conj_vars(a, n2))


def perm_sign(p: tuple[int, ...]) -> int:
    inv = 0
    m = len(p)
    for i in range(m):
        for j in range(i + 1, m):
            if p[i] > p[j]:
                inv += 1
    return -1 if (inv & 1) else 1


# ---------------------------------------------------------------------------
# Check 1: Exact rational margins (4 <= n <= 10) and n >= 11 analytic anchors
# ---------------------------------------------------------------------------
def check_1_two_regime_margins() -> None:
    def C_n(n: int) -> Fraction:
        nf = math.factorial(n)
        return Fraction(nf * nf, int_pow(n, n))

    def D_n(n: int, r: Fraction) -> Fraction:
        return frac_pow(Fraction(1, 1) - r, n - 1) * (Fraction(1, 1) + (n - 1) * r)

    def E_m_binom(m: int, r: Fraction) -> Fraction:
        total = Fraction(0, 1)
        for k in range(m + 1):
            total += math.comb(m, k) * math.factorial(k) * frac_pow(r, k) * frac_pow(Fraction(1, 1) - r, m - k)
        return total

    # Verify symbolic polynomial identity E_m(r) = sum_{k=0}^m C(m,k) (!k) r^k for 1 <= m <= 10
    subfact = [1, 0]
    for k in range(2, 12):
        subfact.append((k - 1) * (subfact[-1] + subfact[-2]))
    r_var = p_var(0)
    one_minus_r = p_sub(p_const(1), r_var)
    for m in range(1, 11):
        lhs_poly = p_zero()
        for k in range(m + 1):
            term = p_const(math.comb(m, k) * math.factorial(k))
            for _ in range(k):
                term = p_mul(term, r_var)
            for _ in range(m - k):
                term = p_mul(term, one_minus_r)
            lhs_poly = p_add(lhs_poly, term)
        rhs_poly = p_zero()
        for k in range(m + 1):
            term = p_const(math.comb(m, k) * subfact[k])
            for _ in range(k):
                term = p_mul(term, r_var)
            rhs_poly = p_add(rhs_poly, term)
        require(lhs_poly == rhs_poly, f"E_{m}(r) derangement identity mismatch")

    cutpoints = {
        4: Fraction(39, 100),
        5: Fraction(3, 8),
        6: Fraction(2, 6),
        7: Fraction(2, 7),
        8: Fraction(2, 8),
        9: Fraction(2, 9),
        10: Fraction(2, 10),
    }
    expected_table1 = {
        4: (19, 59),
        5: (35, 788),
        6: (44, 3971),
        7: (38, 15382),
        8: (41, 55591),
        9: (47, 205963),
        10: (53, 812259),
    }
    for n, r0 in cutpoints.items():
        cn = C_n(n)
        an = frac_div(Fraction(n - 2, 2 * (n - 1)) * cn, cn - 1)
        dn = D_n(n, r0)
        enm1 = E_m_binom(n - 1, r0)
        d1 = an - frac_div(dn, Fraction(1, 1) - r0 * r0)
        d2 = (cn - 1) * (Fraction(1, 1) - dn) - (enm1 - 1)
        require(d1 > 0, f"n={n} delta_1 <= 0: {d1}")
        require(d2 > 0, f"n={n} delta_2 <= 0: {d2}")
        t1_d1 = (1000 * d1.numerator) // d1.denominator
        t1_d2 = (1000 * d2.numerator) // d2.denominator
        require((t1_d1, t1_d2) == expected_table1[n], f"n={n} Table 1 mismatch: {(t1_d1, t1_d2)}")
        if n == 4:
            require(d1 == Fraction(26543, 1390000), f"n=4 delta_1 unexpected: {d1}")
            require(d2 == Fraction(4750083, 80000000), f"n=4 delta_2 unexpected: {d2}")

    # Verify exact rational anchors for n >= 11 analytic proof:
    # 1) e > 1 + 1 + 1/2 + 1/6 = 8/3 => 3 / e^2 < 27/64 < 9/20 = (11-2)/(2*(11-1))
    e_lb = Fraction(8, 3)
    require(frac_div(Fraction(3, 1), e_lb * e_lb) < Fraction(9, 20), "3/e^2 < 9/20 anchor failed")
    # 2) At x = 2/11: -x/3 + (3/2) x^2 = x * (-1/3 + 3x/2) = (2/11)*(-1/3 + 3/11) < 0
    x11 = Fraction(2, 11)
    require(-Fraction(1, 3) * x11 + Fraction(3, 2) * x11 * x11 < 0, "log-tail quadratic term >= 0 at n=11")
    # 3) C_11 > 2^12 and D_11(2/11) < 1/2
    require(C_n(11) > int_pow(2, 12), "C_11 <= 2^12")
    require(D_n(11, x11) < Fraction(1, 2), "D_11(2/11) >= 1/2")
    # 4) (n+1)*(n/(n+1))^n > (n+1)/e > 2 for n >= 11 (using e < 11/4: 12/(11/4) = 48/11 > 4 > 2)
    e_ub = Fraction(11, 4)
    require(frac_div(Fraction(12, 1), e_ub) > 2, "C_{n+1}/C_n > 2 anchor failed")

    print("CHECK_1_TWO_REGIME_MARGINS (E_m identity m=1..10, exact delta_1/delta_2 n=4..10, n>=11 anchors): PASS")


# ---------------------------------------------------------------------------
# Check 2: Symbolic Hermitian SOS identities in Q[x, xbar] for n = 2, 3, 4
# ---------------------------------------------------------------------------
def check_2_symbolic_hermitian_sos() -> None:
    for n in (2, 3, 4):
        n2 = n * n
        X = [[p_var(i * n + j) for j in range(n)] for i in range(n)]
        Xb = [[p_var(n2 + i * n + j) for j in range(n)] for i in range(n)]
        row_norms = []
        for i in range(n):
            rn = p_zero()
            for j in range(n):
                rn = p_add(rn, p_mul(X[i][j], Xb[i][j]))
            row_norms.append(rn)

        prod_norms = p_const(1)
        for rn in row_norms:
            prod_norms = p_mul(prod_norms, rn)

        # Build exact perm_n and det_n
        perm_p = p_zero()
        det_p = p_zero()
        for pi in itertools.permutations(range(n)):
            mon = p_const(1)
            for i in range(n):
                mon = p_mul(mon, X[i][pi[i]])
            perm_p = p_add(perm_p, mon)
            if perm_sign(pi) == 1:
                det_p = p_add(det_p, mon)
            else:
                det_p = p_sub(det_p, mon)
        perm_sq = p_norm2(perm_p, n2)
        det_sq = p_norm2(det_p, n2)

        # Exact n=2 identity: ||R_1||^2 ||R_2||^2 - |perm_2|^2 = |x11 x21bar - x12 x22bar|^2
        if n == 2:
            diff2 = p_sub(prod_norms, perm_sq)
            expr2 = p_sub(p_mul(X[0][0], Xb[1][0]), p_mul(X[0][1], Xb[1][1]))
            require(diff2 == p_norm2(expr2, n2), "n=2 exact Cauchy-Schwarz identity mismatch")

        # 2a. Elementary raising/lowering SOS for ordinary Carlen--Lieb--Loss:
        # f^{(k)}_S = perm(rows 0..k-1, cols S)
        f_layers: list[dict[tuple[int, ...], Poly]] = [{(): p_const(1)}]
        for k in range(1, n + 1):
            z = X[k - 1]
            zb = Xb[k - 1]
            prev = f_layers[-1]
            curr: dict[tuple[int, ...], Poly] = {}
            for T in itertools.combinations(range(n), k):
                acc = p_zero()
                for idx_pos, col in enumerate(T):
                    sub = T[:idx_pos] + T[idx_pos + 1 :]
                    acc = p_add(acc, p_mul(z[col], prev[sub]))
                curr[T] = acc
            f_layers.append(curr)

        require(f_layers[n][tuple(range(n))] == perm_p, f"n={n} layer-n != perm_n")

        # Verify step identity and telescope sum for k = 1 .. n-1 (mapping k -> k+1)
        sos_cll = p_zero()
        for k in range(1, n):
            z = X[k]
            zb = Xb[k]
            f_k = f_layers[k]
            f_kp1 = f_layers[k + 1]

            # Compute ||f_k||^2, B, T_0, ||M_z f_k||^2, ||D_z f_k||^2, U_k, V_k
            norm_fk = p_zero()
            T0 = p_zero()
            for S, val in f_k.items():
                v2 = p_norm2(val, n2)
                norm_fk = p_add(norm_fk, v2)
                z_in_S = p_zero()
                for i in S:
                    z_in_S = p_add(z_in_S, p_mul(z[i], zb[i]))
                T0 = p_add(T0, p_mul(v2, z_in_S))
            B = p_mul(row_norms[k], norm_fk)

            norm_Mz = p_zero()
            for val in f_kp1.values():
                norm_Mz = p_add(norm_Mz, p_norm2(val, n2))

            norm_Dz = p_zero()
            for Uset in itertools.combinations(range(n), k - 1):
                u_s = set(Uset)
                acc = p_zero()
                for i in range(n):
                    if i not in u_s:
                        S = tuple(sorted(Uset + (i,)))
                        acc = p_add(acc, p_mul(zb[i], f_k[S]))
                norm_Dz = p_add(norm_Dz, p_norm2(acc, n2))

            # Commutation identity: ||M_z f||^2 - ||D_z f||^2 = B - 2 T_0
            require(
                p_sub(norm_Mz, norm_Dz) == p_sub(B, p_scale(T0, 2)),
                f"n={n} k={k} commutation identity failed",
            )

            # Explicit SOS defects U_k and V_k
            U_k = p_zero()
            for T in itertools.combinations(range(n), k + 1):
                for a_pos in range(k + 1):
                    for b_pos in range(a_pos + 1, k + 1):
                        i = T[a_pos]
                        j = T[b_pos]
                        Ti = T[:a_pos] + T[a_pos + 1 :]
                        Tj = T[:b_pos] + T[b_pos + 1 :]
                        term = p_sub(p_mul(z[i], f_k[Ti]), p_mul(z[j], f_k[Tj]))
                        U_k = p_add(U_k, p_norm2(term, n2))

            V_k = p_zero()
            for Sset in itertools.combinations(range(n), k - 1):
                s_set = set(Sset)
                outside = [i for i in range(n) if i not in s_set]
                for a_pos in range(len(outside)):
                    for b_pos in range(a_pos + 1, len(outside)):
                        i = outside[a_pos]
                        j = outside[b_pos]
                        Si = tuple(sorted(Sset + (i,)))
                        Sj = tuple(sorted(Sset + (j,)))
                        term = p_sub(p_mul(zb[i], f_k[Si]), p_mul(zb[j], f_k[Sj]))
                        V_k = p_add(V_k, p_norm2(term, n2))

            step_lhs = p_sub(p_scale(B, Fraction((k + 1) * (n - k), n)), norm_Mz)
            step_rhs = p_add(p_scale(U_k, Fraction(n - k - 1, n)), p_scale(V_k, Fraction(k + 1, n)))
            require(step_lhs == step_rhs, f"n={n} k={k} raising/lowering SOS mismatch")

            # Multiply by trailing step constants and row norms
            weight = p_const(1)
            for j_row in range(k + 1, n):
                step_const = Fraction((j_row + 1) * (n - j_row), n)
                weight = p_mul(weight, p_scale(row_norms[j_row], step_const))
            sos_cll = p_add(sos_cll, p_mul(weight, step_rhs))

        cn = Fraction(math.factorial(n) * math.factorial(n), int_pow(n, n))
        require(
            p_sub(p_scale(prod_norms, cn), perm_sq) == sos_cll,
            f"n={n} full ordinary CLL Hermitian SOS mismatch",
        )

        # 2b. Exterior-algebra Lagrange Hermitian SOS for Hadamard:
        # prod ||R_i||^2 - |det_n|^2 = sum_{k=1}^{n-1} (prod_{j>k} ||R_j||^2) ||iota_{R_k bar}(R_0 ^ ... ^ R_{k-1})||^2
        # Build wedge_k: dict[tuple[int,...] of size k, Poly]
        wedge_layers: list[dict[tuple[int, ...], Poly]] = [{(): p_const(1)}]
        for k in range(1, n + 1):
            z = X[k - 1]
            prev = wedge_layers[-1]
            curr = {}
            for T in itertools.combinations(range(n), k):
                acc = p_zero()
                for pos, col in enumerate(T):
                    sub = T[:pos] + T[pos + 1 :]
                    sgn = -1 if ((k - 1 - pos) & 1) else 1
                    term = p_mul(prev[sub], z[col])
                    acc = p_add(acc, term) if sgn == 1 else p_sub(acc, term)
                curr[T] = acc
            wedge_layers.append(curr)
        require(wedge_layers[n][tuple(range(n))] == det_p, f"n={n} wedge_n != det_n")

        sos_had = p_zero()
        for k in range(1, n):
            zb = Xb[k]
            w_prev = wedge_layers[k]
            # Interior product iota_{zb}(w_prev) is a (k-1)-form:
            # coeff on U (|U|=k-1) is sum_{col not in U} sign(col, U) * zb[col] * w_prev[sorted(U + (col,))]
            iota_norm2 = p_zero()
            for Uset in itertools.combinations(range(n), k - 1):
                u_s = set(Uset)
                acc = p_zero()
                for col in range(n):
                    if col not in u_s:
                        S = tuple(sorted(Uset + (col,)))
                        pos = S.index(col)
                        sgn = -1 if (pos & 1) else 1
                        term = p_mul(zb[col], w_prev[S])
                        acc = p_add(acc, term) if sgn == 1 else p_sub(acc, term)
                iota_norm2 = p_add(iota_norm2, p_norm2(acc, n2))
            tail = p_const(1)
            for j_row in range(k + 1, n):
                tail = p_mul(tail, row_norms[j_row])
            sos_had = p_add(sos_had, p_mul(tail, iota_norm2))
        require(p_sub(prod_norms, det_sq) == sos_had, f"n={n} Hadamard Hermitian SOS mismatch")

        # 2c. All-n partial joint Hermitian SOS:
        # First two rows identity:
        # (2(n-1)/n)||R0||^2||R1||^2 - ||f_2||^2 - ((n-2)/n)||R0 ^ R1||^2
        #   = 2 * (1/n) * sum_{i<j} |x_{0i} xbar_{1i} - x_{0j} xbar_{1j}|^2
        norm_f2 = p_zero()
        for val in f_layers[2].values():
            norm_f2 = p_add(norm_f2, p_norm2(val, n2))
        norm_w2 = p_zero()
        for val in wedge_layers[2].values():
            norm_w2 = p_add(norm_w2, p_norm2(val, n2))
        two_row_sos = p_zero()
        for i in range(n):
            for j in range(i + 1, n):
                diff_ij = p_sub(p_mul(X[0][i], Xb[1][i]), p_mul(X[0][j], Xb[1][j]))
                two_row_sos = p_add(two_row_sos, p_norm2(diff_ij, n2))
        two_row_sos = p_scale(two_row_sos, Fraction(2, n))
        two_row_lhs = p_sub(
            p_sub(p_scale(p_mul(row_norms[0], row_norms[1]), Fraction(2 * (n - 1), n)), norm_f2),
            p_scale(norm_w2, Fraction(n - 2, n)),
        )
        require(two_row_lhs == two_row_sos, f"n={n} two-row partial joint SOS mismatch")

        # Assemble full partial joint SOS:
        # C_n prod ||R_i||^2 - |perm_n|^2 - C_n * ((n-2)/(2(n-1))) * |det_n|^2
        # = (trailing const * prod_{j>=2} ||R_j||^2) * two_row_sos
        #   + sum_{k=2}^{n-1} (trailing weight) * step_k_SOS
        #   + C_n * ((n-2)/(2(n-1))) * (||R0 ^ R1||^2 * prod_{j>=2} ||R_j||^2 - |det_n|^2)
        alpha_n = cn * Fraction(n - 2, 2 * (n - 1))
        if n == 3:
            require(alpha_n == cn - 1 and alpha_n == Fraction(1, 3), "n=3 partial joint coefficient != 1/3")
        # Verify the remainder ||R0 ^ R1||^2 * prod_{j>=2} ||R_j||^2 - |det_n|^2 = sum_{k=2}^{n-1} ...
        tail_had = p_zero()
        for k in range(2, n):
            zb = Xb[k]
            w_prev = wedge_layers[k]
            iota_norm2 = p_zero()
            for Uset in itertools.combinations(range(n), k - 1):
                u_s = set(Uset)
                acc = p_zero()
                for col in range(n):
                    if col not in u_s:
                        S = tuple(sorted(Uset + (col,)))
                        pos = S.index(col)
                        sgn = -1 if (pos & 1) else 1
                        term = p_mul(zb[col], w_prev[S])
                        acc = p_add(acc, term) if sgn == 1 else p_sub(acc, term)
                iota_norm2 = p_add(iota_norm2, p_norm2(acc, n2))
            tail = p_const(1)
            for j_row in range(k + 1, n):
                tail = p_mul(tail, row_norms[j_row])
            tail_had = p_add(tail_had, p_mul(tail, iota_norm2))
        prod_from_2 = p_const(1)
        for j_row in range(2, n):
            prod_from_2 = p_mul(prod_from_2, row_norms[j_row])
        require(p_sub(p_mul(norm_w2, prod_from_2), det_sq) == tail_had, f"n={n} tail Hadamard SOS mismatch")

        # Trailing constant product from k=2..n-1
        c_tail = Fraction(1, 1)
        for j_row in range(2, n):
            c_tail *= Fraction((j_row + 1) * (n - j_row), n)
        require(c_tail * Fraction(2 * (n - 1), n) == cn, f"n={n} c_tail product != C_n")
        # Build partial joint RHS directly from SOS pieces
        pj_rhs = p_mul(p_scale(prod_from_2, c_tail), two_row_sos)
        pj_rhs = p_add(pj_rhs, p_scale(tail_had, alpha_n))
        for k in range(2, n):
            z = X[k]
            zb = Xb[k]
            f_k = f_layers[k]
            U_k = p_zero()
            for T in itertools.combinations(range(n), k + 1):
                for a_pos in range(k + 1):
                    for b_pos in range(a_pos + 1, k + 1):
                        i = T[a_pos]
                        j = T[b_pos]
                        Ti = T[:a_pos] + T[a_pos + 1 :]
                        Tj = T[:b_pos] + T[b_pos + 1 :]
                        U_k = p_add(U_k, p_norm2(p_sub(p_mul(z[i], f_k[Ti]), p_mul(z[j], f_k[Tj])), n2))
            V_k = p_zero()
            for Sset in itertools.combinations(range(n), k - 1):
                s_set = set(Sset)
                outside = [i for i in range(n) if i not in s_set]
                for a_pos in range(len(outside)):
                    for b_pos in range(a_pos + 1, len(outside)):
                        i = outside[a_pos]
                        j = outside[b_pos]
                        Si = tuple(sorted(Sset + (i,)))
                        Sj = tuple(sorted(Sset + (j,)))
                        V_k = p_add(V_k, p_norm2(p_sub(p_mul(zb[i], f_k[Si]), p_mul(zb[j], f_k[Sj])), n2))
            step_rhs = p_add(p_scale(U_k, Fraction(n - k - 1, n)), p_scale(V_k, Fraction(k + 1, n)))
            weight = p_const(1)
            for j_row in range(k + 1, n):
                weight = p_mul(weight, p_scale(row_norms[j_row], Fraction((j_row + 1) * (n - j_row), n)))
            pj_rhs = p_add(pj_rhs, p_mul(weight, step_rhs))

        pj_lhs = p_sub(p_sub(p_scale(prod_norms, cn), perm_sq), p_scale(det_sq, alpha_n))
        require(pj_lhs == pj_rhs, f"n={n} partial joint Hermitian SOS mismatch")

        # 2d. Free-variable symbolic check of Lemma 2.1 (independent f_S) and Lemma 2.2(a) (arbitrary V)
        # Also verify scalar degree-0 case (k=1 in Lemma 2.2(a)): ||V||^2 ||R||^2 - ||V ^ R||^2 = 0 = ||iota_{Rbar} V||^2
        nv0 = n + 1
        zf0 = [p_var(i) for i in range(n)]
        zfb0 = [p_var(nv0 + i) for i in range(n)]
        v0 = p_var(n)
        z0_n2 = p_zero()
        for i in range(n):
            z0_n2 = p_add(z0_n2, p_mul(zf0[i], zfb0[i]))
        v0_n2 = p_norm2(v0, nv0)
        wedge0_n2 = p_zero()
        for i in range(n):
            wedge0_n2 = p_add(wedge0_n2, p_norm2(p_mul(v0, zf0[i]), nv0))
        require(p_sub(p_mul(v0_n2, z0_n2), wedge0_n2) == p_zero(), f"free-var n={n} k=1 scalar exterior Lagrange fail")

        for k_free in range(1, n):
            subsets_k = list(itertools.combinations(range(n), k_free))
            m_k = len(subsets_k)
            nv = n + m_k
            zf = [p_var(i) for i in range(n)]
            zfb = [p_var(nv + i) for i in range(n)]
            ff = {S: p_var(n + idx) for idx, S in enumerate(subsets_k)}
            z_norm2 = p_zero()
            for i in range(n):
                z_norm2 = p_add(z_norm2, p_mul(zf[i], zfb[i]))
            f_norm2 = p_zero()
            T0_f = p_zero()
            for S, fv in ff.items():
                fn2 = p_norm2(fv, nv)
                f_norm2 = p_add(f_norm2, fn2)
                z_in = p_zero()
                for i in S:
                    z_in = p_add(z_in, p_mul(zf[i], zfb[i]))
                T0_f = p_add(T0_f, p_mul(fn2, z_in))
            B_f = p_mul(z_norm2, f_norm2)
            # M_z f and D_z f norms
            norm_Mz_f = p_zero()
            for T in itertools.combinations(range(n), k_free + 1):
                acc = p_zero()
                for pos, col in enumerate(T):
                    sub = T[:pos] + T[pos + 1 :]
                    acc = p_add(acc, p_mul(zf[col], ff[sub]))
                norm_Mz_f = p_add(norm_Mz_f, p_norm2(acc, nv))
            norm_Dz_f = p_zero()
            for Uset in itertools.combinations(range(n), k_free - 1):
                u_s = set(Uset)
                acc = p_zero()
                for col in range(n):
                    if col not in u_s:
                        S = tuple(sorted(Uset + (col,)))
                        acc = p_add(acc, p_mul(zfb[col], ff[S]))
                norm_Dz_f = p_add(norm_Dz_f, p_norm2(acc, nv))
            require(p_sub(norm_Mz_f, norm_Dz_f) == p_sub(B_f, p_scale(T0_f, 2)), f"free-var n={n} k={k_free} comm fail")
            # U_k and V_k for free f
            U_f = p_zero()
            for T in itertools.combinations(range(n), k_free + 1):
                for a_p in range(k_free + 1):
                    for b_p in range(a_p + 1, k_free + 1):
                        ci, cj = T[a_p], T[b_p]
                        Ti = T[:a_p] + T[a_p + 1 :]
                        Tj = T[:b_p] + T[b_p + 1 :]
                        U_f = p_add(U_f, p_norm2(p_sub(p_mul(zf[ci], ff[Ti]), p_mul(zf[cj], ff[Tj])), nv))
            V_f = p_zero()
            for Uset in itertools.combinations(range(n), k_free - 1):
                u_s = set(Uset)
                out = [c for c in range(n) if c not in u_s]
                for a_p in range(len(out)):
                    for b_p in range(a_p + 1, len(out)):
                        ci, cj = out[a_p], out[b_p]
                        Si = tuple(sorted(Uset + (ci,)))
                        Sj = tuple(sorted(Uset + (cj,)))
                        V_f = p_add(V_f, p_norm2(p_sub(p_mul(zfb[ci], ff[Si]), p_mul(zfb[cj], ff[Sj])), nv))
            lhs_f = p_sub(p_scale(B_f, Fraction((k_free + 1) * (n - k_free), n)), norm_Mz_f)
            rhs_f = p_add(p_scale(U_f, Fraction(n - k_free - 1, n)), p_scale(V_f, Fraction(k_free + 1, n)))
            require(lhs_f == rhs_f, f"free-var n={n} k={k_free} step SOS fail")

            # Free-variable exterior Lagrange identity: ||V||^2 ||R||^2 - ||V ^ R||^2 = ||iota_{Rbar} V||^2
            wedge_n2 = p_zero()
            for T in itertools.combinations(range(n), k_free + 1):
                acc = p_zero()
                for pos, col in enumerate(T):
                    sub = T[:pos] + T[pos + 1 :]
                    sgn = -1 if ((k_free - pos) & 1) else 1
                    term = p_mul(ff[sub], zf[col])
                    acc = p_add(acc, term) if sgn == 1 else p_sub(acc, term)
                wedge_n2 = p_add(wedge_n2, p_norm2(acc, nv))
            iota_n2 = p_zero()
            for Uset in itertools.combinations(range(n), k_free - 1):
                u_s = set(Uset)
                acc = p_zero()
                for col in range(n):
                    if col not in u_s:
                        S = tuple(sorted(Uset + (col,)))
                        pos = S.index(col)
                        sgn = -1 if (pos & 1) else 1
                        term = p_mul(zfb[col], ff[S])
                        acc = p_add(acc, term) if sgn == 1 else p_sub(acc, term)
                iota_n2 = p_add(iota_n2, p_norm2(acc, nv))
            require(p_sub(B_f, wedge_n2) == iota_n2, f"free-var n={n} k={k_free} exterior Lagrange fail")

        # 2e. Frobenius Muirhead SOS check for n = 2, 3: (sum r_i)^n - n^n prod r_i
        if n in (2, 3):
            frob = p_zero()
            for rn in row_norms:
                frob = p_add(frob, rn)
            frob_n = p_const(1)
            for _ in range(n):
                frob_n = p_mul(frob_n, frob)
            amgm_diff = p_sub(frob_n, p_scale(prod_norms, int_pow(n, n)))
            if n == 2:
                d01 = p_sub(row_norms[0], row_norms[1])
                require(amgm_diff == p_mul(d01, d01), "n=2 Frobenius AM-GM SOS mismatch")
            elif n == 3:
                # Exact n=3 Robin-Hood / Muirhead SOS identity:
                # (r0+r1+r2)^3 - 27 r0 r1 r2 = (1/2) * sum_{i<j} (r_i + r_j + 7 r_k)(r_i - r_j)^2
                rhs3 = p_zero()
                for i, j, k_idx in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                    w_ijk = p_add(p_add(row_norms[i], row_norms[j]), p_scale(row_norms[k_idx], 7))
                    dij = p_sub(row_norms[i], row_norms[j])
                    rhs3 = p_add(rhs3, p_scale(p_mul(w_ijk, p_mul(dij, dij)), Fraction(1, 2)))
                require(amgm_diff == rhs3, "n=3 Frobenius AM-GM SOS mismatch")

    print("CHECK_2_SYMBOLIC_HERMITIAN_SOS (n=2,3,4 free-var & matrix SOS, Frobenius n=2,3): PASS")


# ---------------------------------------------------------------------------
# Check 3: Exact n = 3 compact 5x5 Hermitian Gram Q
# ---------------------------------------------------------------------------
def check_3_n3_compact_hermitian_gram() -> None:
    Q = [
        [4, -1, -1, -1, -1],
        [-1, 6, 2, -3, -4],
        [-1, 2, 6, -4, -3],
        [-1, -3, -4, 6, 2],
        [-1, -4, -3, 2, 6],
    ]
    # Exact characteristic polynomial det(lam I - Q) in Z[lam]
    lam = p_var(0)
    M = [[p_sub(lam, p_const(Q[i][j])) if i == j else p_const(-Q[i][j]) for j in range(5)] for i in range(5)]
    cp = p_zero()
    for pi in itertools.permutations(range(5)):
        prod = p_const(perm_sign(pi))
        for i in range(5):
            prod = p_mul(prod, M[i][pi[i]])
        cp = p_add(cp, prod)
    # Expected: lam * (lam - 3) * (lam - 5)^2 * (lam - 15)
    expected_cp = p_mul(
        p_mul(lam, p_sub(lam, p_const(3))),
        p_mul(p_mul(p_sub(lam, p_const(5)), p_sub(lam, p_const(5))), p_sub(lam, p_const(15))),
    )
    require(cp == expected_cp, f"Q charpoly mismatch: {cp} != {expected_cp}")

    # Full symbolic identity in Z[x, xbar]
    n = 3
    n2 = 9
    X = [[p_var(i * 3 + j) for j in range(3)] for i in range(3)]
    Xb = [[p_var(n2 + i * 3 + j) for j in range(3)] for i in range(3)]
    row_norms = []
    for i in range(3):
        rn = p_zero()
        for j in range(3):
            rn = p_add(rn, p_mul(X[i][j], Xb[i][j]))
        row_norms.append(rn)
    prod_norms = p_mul(p_mul(row_norms[0], row_norms[1]), row_norms[2])

    perm_p = p_zero()
    det_p = p_zero()
    for pi in itertools.permutations(range(3)):
        mon = p_mul(p_mul(X[0][pi[0]], X[1][pi[1]]), X[2][pi[2]])
        perm_p = p_add(perm_p, mon)
        det_p = p_add(det_p, mon) if perm_sign(pi) == 1 else p_sub(det_p, mon)
    lhs = p_sub(p_sub(p_scale(prod_norms, 12), p_scale(p_norm2(perm_p, n2), 9)), p_scale(p_norm2(det_p, n2), 3))

    rhs = p_zero()
    for r in range(3):
        p_row, q_row = [i for i in range(3) if i != r]
        for a in range(3):
            b, c = [j for j in range(3) if j != a]
            m_vec = [
                p_mul(p_mul(X[p_row][a], X[q_row][a]), Xb[r][a]),
                p_mul(p_mul(X[p_row][a], X[q_row][b]), Xb[r][b]),
                p_mul(p_mul(X[p_row][b], X[q_row][a]), Xb[r][b]),
                p_mul(p_mul(X[p_row][a], X[q_row][c]), Xb[r][c]),
                p_mul(p_mul(X[p_row][c], X[q_row][a]), Xb[r][c]),
            ]
            m_conj = [p_conj_vars(v, n2) for v in m_vec]
            for u in range(5):
                for v in range(5):
                    if Q[u][v] != 0:
                        rhs = p_add(rhs, p_scale(p_mul(m_conj[u], m_vec[v]), Q[u][v]))

    require(lhs == rhs, "n=3 compact 5x5 Hermitian Gram identity mismatch")
    print(f"CHECK_3_N3_COMPACT_HERMITIAN_GRAM (Spec={{15,5,5,3,0}}, terms={len(lhs)}, residual=0): PASS")


# ---------------------------------------------------------------------------
# Check 4: Exact n = 4 real sharp joint SOS (29-parameter Fraction LDL^T)
# ---------------------------------------------------------------------------
def exact_ldlt_strictly_pos(mat: list[list[Fraction]]) -> Fraction:
    """Perform exact Fraction LDL^T on symmetric matrix; require all pivots > 0; return min pivot."""
    m = len(mat)
    L = [[Fraction(0, 1) for _ in range(m)] for _ in range(m)]
    D = [Fraction(0, 1) for _ in range(m)]
    for i in range(m):
        L[i][i] = Fraction(1, 1)
        for j in range(i):
            s = mat[i][j]
            for k in range(j):
                s -= L[i][k] * L[j][k] * D[k]
            L[i][j] = frac_div(s, D[j])
        s = mat[i][i]
        for k in range(i):
            s -= L[i][k] * L[i][k] * D[k]
        require(s > 0, f"LDL^T non-positive pivot at index {i}: {s}")
        D[i] = s
    return min(D)


def check_4_n4_real_sharp_joint_sos() -> None:
    x_rat = [
        Fraction(9, 4), Fraction(1, 24), Fraction(-7, 16), Fraction(-3, 32),
        Fraction(9, 4), Fraction(11, 64), Fraction(-1, 2), Fraction(-3, 128),
        Fraction(13, 24), Fraction(-7, 32), Fraction(-1, 1), Fraction(15, 32),
        Fraction(9, 4), Fraction(-1, 24), Fraction(1, 2), Fraction(-59, 256),
        Fraction(-1, 32), Fraction(-19, 64), Fraction(-1, 16), Fraction(9, 4),
        Fraction(1, 4), Fraction(1, 32), Fraction(-3, 4), Fraction(-11, 64),
        Fraction(-5, 8), Fraction(31, 64), Fraction(1, 32), Fraction(9, 32),
        Fraction(-11, 64),
    ]
    require(len(x_rat) == 29, "expected 29 rational parameters")
    # Verify reduced denominator LCM is 768 and max denominator is 256
    den_lcm = 1
    for qv in x_rat:
        den_lcm = math.lcm(den_lcm, qv.denominator)
    require(den_lcm == 768 and max(qv.denominator for qv in x_rat) == 256, f"unexpected denom stats: lcm={den_lcm}")

    # Partition all 4^4 = 256 words by column-parity support
    blocks: dict[tuple[int, ...], list[tuple[int, int, int, int]]] = {}
    for w in itertools.product(range(4), repeat=4):
        parity = tuple(c for c in range(4) if (w.count(c) & 1) == 1)
        blocks.setdefault(parity, []).append(w)

    require(len(blocks[()]) == 40, "weight-0 block size != 40")
    wt2_keys = sorted(k for k in blocks if len(k) == 2)
    require(len(wt2_keys) == 6, "number of weight-2 blocks != 6")
    for k in wt2_keys:
        require(len(blocks[k]) == 32, f"weight-2 block {k} size != 32")
    require(len(blocks[(0, 1, 2, 3)]) == 24, "weight-4 block size != 24")

    # Canonical orbit key under S_4^row x S_4^col x Z/2_swap
    col_perms = list(itertools.permutations(range(4)))

    def canon_pair(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[tuple[int, int], ...]:
        best: tuple[tuple[int, int], ...] | None = None
        for cp in col_perms:
            p1 = tuple(sorted((cp[a[r]], cp[b[r]]) for r in range(4)))
            p2 = tuple(sorted((cp[b[r]], cp[a[r]]) for r in range(4)))
            cand = p1 if p1 < p2 else p2
            if best is None or cand < best:
                best = cand
        require(best is not None, "canon_pair empty")
        return best  # type: ignore[return-value]

    # Assign orbit IDs by first-appearance scanning weight-0 block then weight-2 (0,1) block
    orbit_to_id: dict[tuple[tuple[int, int], ...], int] = {}
    rep_blocks = [blocks[()], blocks[(0, 1)]]
    for bl in rep_blocks:
        m = len(bl)
        for i in range(m):
            for j in range(i, m):
                key = canon_pair(bl[i], bl[j])
                if key not in orbit_to_id:
                    orbit_to_id[key] = len(orbit_to_id)
    require(len(orbit_to_id) == 29, f"expected 29 orbits, got {len(orbit_to_id)}")

    def build_gram(bl: list[tuple[int, ...]]) -> list[list[Fraction]]:
        m = len(bl)
        Q = [[Fraction(0, 1) for _ in range(m)] for _ in range(m)]
        for i in range(m):
            for j in range(i, m):
                val = x_rat[orbit_to_id[canon_pair(bl[i], bl[j])]]
                Q[i][j] = val
                Q[j][i] = val
        return Q

    # Check exact row sums = 0 and exact Fraction LDL^T on leading (m-1)x(m-1) submatrix
    # Note: symmetric matrix Q with Q*1 = 0 and leading (m-1)x(m-1) strictly PD is automatically PSD of rank m-1!
    Q0 = build_gram(blocks[()])
    for row in Q0:
        require(sum(row) == 0, "Q_wt0 row sum != 0")
    min_piv0 = exact_ldlt_strictly_pos([row[:39] for row in Q0[:39]])
    require(min_piv0 == Fraction(220836553537145, 305168243927192), f"unexpected min_piv0: {min_piv0}")

    Q2_rep = build_gram(blocks[(0, 1)])
    for bk in wt2_keys:
        Q2_b = Q2_rep if bk == (0, 1) else build_gram(blocks[bk])
        for row in Q2_b:
            require(sum(row) == 0, f"Q_wt2 {bk} row sum != 0")
        min_piv_b = exact_ldlt_strictly_pos([row[:31] for row in Q2_b[:31]])
        require(min_piv_b > 0, f"non-positive min_piv2 for {bk}: {min_piv_b}")
        if bk == (0, 1):
            require(min_piv_b == Fraction(10324756161, 15287847808), f"unexpected min_piv2 for (0,1): {min_piv_b}")

    # Full symbolic degree-8 expansion across weight-0 and all 6 weight-2 blocks
    gram_poly: dict[tuple[int, ...], Fraction] = {}
    active_keys = [()] + wt2_keys
    for bk in active_keys:
        bl = blocks[bk]
        Q = Q0 if bk == () else build_gram(bl)
        m = len(bl)
        for i in range(m):
            wi = bl[i]
            for j in range(m):
                c = Q[i][j]
                if c == 0:
                    continue
                wj = bl[j]
                exps = [0] * 16
                for r in range(4):
                    exps[r * 4 + wi[r]] += 1
                    exps[r * 4 + wj[r]] += 1
                ek = tuple(exps)
                v = gram_poly.get(ek, Fraction(0, 1)) + c
                if v == 0:
                    gram_poly.pop(ek, None)
                else:
                    gram_poly[ek] = v

    # Build target: (9/4) prod ||R_i||^2 - perm_4(X)^2 - (5/4) det_4(X)^2
    target_poly: dict[tuple[int, ...], Fraction] = {}
    for w in itertools.product(range(4), repeat=4):
        exps = [0] * 16
        for r in range(4):
            exps[r * 4 + w[r]] += 2
        ek = tuple(exps)
        target_poly[ek] = target_poly.get(ek, Fraction(0, 1)) + Fraction(9, 4)

    perms4 = list(itertools.permutations(range(4)))
    signs4 = [perm_sign(p) for p in perms4]
    for a_idx, p1 in enumerate(perms4):
        s1 = signs4[a_idx]
        for b_idx, p2 in enumerate(perms4):
            s2 = signs4[b_idx]
            exps = [0] * 16
            for r in range(4):
                exps[r * 4 + p1[r]] += 1
                exps[r * 4 + p2[r]] += 1
            ek = tuple(exps)
            delta = Fraction(-1, 1) - Fraction(5, 4) * (s1 * s2)
            v = target_poly.get(ek, Fraction(0, 1)) + delta
            if v == 0:
                target_poly.pop(ek, None)
            else:
                target_poly[ek] = v

    require(gram_poly == target_poly, f"n=4 symbolic degree-8 mismatch (gram={len(gram_poly)}, target={len(target_poly)})")
    print(f"CHECK_4_N4_REAL_SHARP_JOINT_SOS (29 params, exact LDL^T ranks 39 & 31, {len(target_poly)} monomials, residual=0): PASS")


# ---------------------------------------------------------------------------
# Check 5: Counterexamples, non-monomial orthogonal witness, Gaussian stress
# ---------------------------------------------------------------------------
def gauss_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gauss_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def gauss_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] - b[0], a[1] - b[1])


def gauss_norm2(a: tuple[int, int]) -> int:
    return a[0] * a[0] + a[1] * a[1]


def gauss_perm_det(M: list[list[tuple[int, int]]]) -> tuple[tuple[int, int], tuple[int, int]]:
    n = len(M)
    per = (0, 0)
    det = (0, 0)
    for pi in itertools.permutations(range(n)):
        prod = (1, 0)
        for i in range(n):
            prod = gauss_mul(prod, M[i][pi[i]])
        per = gauss_add(per, prod)
        det = gauss_add(det, prod) if perm_sign(pi) == 1 else gauss_sub(det, prod)
    return per, det


def int_perm(M: list[list[int]]) -> int:
    n = len(M)
    total = 0
    for pi in itertools.permutations(range(n)):
        prod = 1
        for i in range(n):
            prod *= M[i][pi[i]]
        total += prod
    return total


def check_5_counterexamples_and_gaussian_stress() -> None:
    # 5a. Explicit rank-2 counterexample refuting the naive affine Gram-permanent bridge:
    # |perm_n(X)|^2 <= (n!/n^n) per(XX^*) + (1 - n!/n^n) det(XX^*)
    # Take rank-2 X = [[1, 1, 0], [1, 1, 0], [0, 0, 1]]:
    # Rows: R1=(1,1,0), R2=(1,1,0), R3=(0,0,1). det(X) = 0, perm_3(X) = 2, |perm_3|^2 = 4.
    # XX^* = [[2,2,0],[2,2,0],[0,0,1]], per(XX^*) = 8, det(XX^*) = 0.
    # Naive RHS = (6/27)*8 + 0 = 16/9 < 4 = 36/9! Violation = 4 - 16/9 = +20/9!
    # Normalize rows to unit norm (scale R1,R2 by 1/sqrt(2)): |perm_3|^2 = 1, per(XX^*) = 2,
    # Naive RHS = (2/9)*2 = 4/9, violation = 1 - 4/9 = +5/9!
    X_bridge = [[1, 1, 0], [1, 1, 0], [0, 0, 1]]
    G_bridge = [[sum(X_bridge[i][k] * X_bridge[j][k] for k in range(3)) for j in range(3)] for i in range(3)]
    per_X = int_perm(X_bridge)
    per_G = int_perm(G_bridge)
    # Row-normalized violation: (|per X|^2 - (2/9) per(G)) / prod ||R_i||^2
    prod_rn = 2 * 2 * 1
    violation = frac_div(Fraction(per_X * per_X, 1) - Fraction(2, 9) * per_G, Fraction(prod_rn, 1))
    require(per_X == 2 and per_G == 8 and violation == Fraction(5, 9), f"bridge violation unexpected: {violation}")

    # 5b. Non-monomial orthogonal-row strict-gap witness at n = 3:
    # X = [[1, 1, 0], [-1, 1, 0], [0, 0, 1]]
    # Orthogonal rows with ||R1||^2 = 2, ||R2||^2 = 2, ||R3||^2 = 1, prod = 4, perm = 0, det = 2
    # Scaled integer defect: 4*prod - 3*|perm|^2 - 1*|det|^2 = 16 - 0 - 4 = 12 > 0
    X_orth = [[(1, 0), (1, 0), (0, 0)], [(-1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (1, 0)]]
    p_o, d_o = gauss_perm_det(X_orth)
    prod_o = 2 * 2 * 1
    require(gauss_norm2(p_o) == 0 and gauss_norm2(d_o) == 4, "orthogonal witness perm/det mismatch")
    require(4 * prod_o - 3 * gauss_norm2(p_o) - gauss_norm2(d_o) == 12, "orthogonal witness gap != 12")

    # 5c. Deterministic Gaussian-integer stress checks at n = 3, 4, 5
    # Verify (n!)^2 prod ||R_i||^2 - n^n |perm|^2 - ((n!)^2 - n^n) |det|^2 >= 0
    state = 20261220

    def next_int(lo: int, hi: int) -> int:
        nonlocal state
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        return lo + (state % (hi - lo + 1))

    counts = {3: 120, 4: 80, 5: 40}
    total_checked = 0
    for n, num_rand in counts.items():
        nf2 = math.factorial(n) * math.factorial(n)
        nn = int_pow(n, n)
        # Exact equality tests: monomial complex matrix & rank-1 constant-modulus complex matrix
        # Monomial: diagonal phases (1+i, 1-i, i, -1, ...) permuted cyclically
        phases = [(1, 1), (1, -1), (0, 1), (-1, 0), (2, 1)]
        M_mono = [[(0, 0) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            M_mono[i][(i + 1) % n] = phases[i]
        pm, dm = gauss_perm_det(M_mono)
        pr_m = 1
        for i in range(n):
            pr_m *= sum(gauss_norm2(x) for x in M_mono[i])
        gap_m = nf2 * pr_m - nn * gauss_norm2(pm) - (nf2 - nn) * gauss_norm2(dm)
        require(gap_m == 0, f"n={n} monomial matrix did not achieve equality")

        # Rank-1 constant-modulus: u_i * v_j with |v_j|^2 = 5 (using 2+i, 2-i, 1+2i, -1+2i, -2-i)
        u_vec = [(1, 0), (1, 1), (0, -2), (-1, 1), (2, -1)]
        v_vec = [(2, 1), (2, -1), (1, 2), (-1, 2), (-2, -1)]
        M_rk1 = [[gauss_mul(u_vec[i], v_vec[j]) for j in range(n)] for i in range(n)]
        pr1, dr1 = gauss_perm_det(M_rk1)
        pr_r1 = 1
        for i in range(n):
            pr_r1 *= sum(gauss_norm2(x) for x in M_rk1[i])
        gap_r1 = nf2 * pr_r1 - nn * gauss_norm2(pr1) - (nf2 - nn) * gauss_norm2(dr1)
        require(gauss_norm2(dr1) == 0 and gap_r1 == 0, f"n={n} rank-1 constant-modulus matrix did not achieve equality")
        total_checked += 2

        for _ in range(num_rand):
            M_rand = [[(next_int(-3, 3), next_int(-3, 3)) for _ in range(n)] for _ in range(n)]
            pr_v, dr_v = gauss_perm_det(M_rand)
            prod_r = 1
            for i in range(n):
                prod_r *= sum(gauss_norm2(x) for x in M_rand[i])
            gap = nf2 * prod_r - nn * gauss_norm2(pr_v) - (nf2 - nn) * gauss_norm2(dr_v)
            require(gap >= 0, f"n={n} Gaussian-integer violation: gap={gap}")
            total_checked += 1

    print(
        f"CHECK_5_COUNTEREXAMPLES_AND_GAUSSIAN_STRESS "
        f"(bridge_viol=5/9, orth_gap=12, exact_eq+stress={total_checked} matrices, 0 violations): PASS"
    )


def main() -> None:
    check_1_two_regime_margins()
    check_2_symbolic_hermitian_sos()
    check_3_n3_compact_hermitian_gram()
    check_4_n4_real_sharp_joint_sos()
    check_5_counterexamples_and_gaussian_stress()
    print("ALL_CHECKS_PASSED: TRUE")


if __name__ == "__main__":
    main()
