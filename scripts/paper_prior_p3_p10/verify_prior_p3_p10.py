#!/usr/bin/env python3
"""Standalone exact verification script for:
  Rongyu Xu, "The ordinary Chow rank of the permanent in orders three through ten"
  (Hexagon 2611.01338v2).

Runs offline with pure Python standard library only (`python -I -B -S verify_prior_p3_p10.py`),
enforcing a strict AST zero-float guard (no float/complex literals, no `/` true division,
no negative integer exponents) and forced Unix LF output.

Checks independently from first principles:
  1. All-order parity binomial identity and uniform lower-bound ceilings for 3 <= n <= 10.
  2. Even-order half-binomial sum identity for all even 2 <= n <= 32.
  3. All multiplicity-profile central-peak bounds and coefficientwise derivative
     comparisons across all integer partitions of 2 <= n <= 12.
  4. All rank-two Gale types in the septic (n = 7) argument.
  5. Order-9 Gale weight-type bounds for c = 126 - 6P + T - L (D = 5 and D = 4),
     the P_6(s) shadow recurrence (1 <= s <= 12), the large-width saturation bound
     (13 <= s <= 21), and the global nonic excess inequality.
  6. Direct set-union enumeration of all seven order-10 Ferrers-board shadows
     over even subsets of {0, ..., 9}, plus the exact decic terminal arithmetic margins.
"""

import ast
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import sys

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")


def ast_zero_float_guard(source_path: Path) -> None:
    """Verify statically that this script contains no float/complex literals,
    no true-division `/` operators, and no negative integer exponents."""
    tree = ast.parse(source_path.read_text(encoding="utf-8"), filename=str(source_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ in ("float", "complex"):
                raise AssertionError(f"Forbidden numeric constant at line {node.lineno}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden `/` true-division operator at line {node.lineno}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                raise AssertionError(f"Forbidden negative exponent at line {node.lineno}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in ("float", "complex"):
                raise AssertionError(f"Forbidden call to {node.func.id} at line {node.lineno}")


def C(n: int, k: int) -> int:
    return comb(n, k) if 0 <= k <= n else 0


def ceil_fraction(q: Fraction) -> int:
    return -((-q.numerator) // q.denominator)


def partitions(n: int, maximum: int = None):
    if n == 0:
        yield ()
        return
    hi = n if maximum is None or maximum > n else maximum
    for x in range(hi, 0, -1):
        for rest in partitions(n - x, x):
            yield (x,) + rest


def linear_product(powers) -> list:
    out = [1]
    for q in powers:
        nxt = [0] * (len(out) + q)
        for i, v in enumerate(out):
            for a in range(q + 1):
                nxt[i + a] += v
        out = nxt
    return out


def verify_uniform_and_profiles() -> tuple:
    observed = []
    profiles = 0
    derivs = 0
    for n in range(2, 33):
        m = n // 2
        p0 = m % 2 if n % 2 else (m - 1) % 2
        j = m if n % 2 else m - 1
        a = sum(C(n, k) ** 2 for k in range(p0, n + 1, 2))
        assert 2 * a == C(2 * n, n) - (0 if n % 2 else C(n, m))
        bound = Fraction(a, C(n, j))
        if 3 <= n <= 10:
            observed.append(ceil_fraction(bound))
        if n % 2 == 0:
            assert 2 * sum(C(n - 1, k) for k in range(j + 1)) == 2 ** (n - 1)
        if n > 12:
            continue
        for ls in partitions(n):
            coeff = linear_product(ls)
            for par in range(2):
                j0 = min(range(par, n + 1, 2), key=lambda u: abs(2 * u - n))
                telescoped = sum(
                    max(0, coeff[u] - (coeff[u + 2] if u + 2 <= n else 0))
                    for u in range(par, n + 1, 2)
                )
                assert telescoped == coeff[j0]
                assert coeff[j0] <= C(n, j0)
            profiles += 1
            for r in range(1, len(ls) + 1):
                weak = linear_product((n - r + 1,) + (1,) * (r - 1))
                assert all(x >= y for x, y in zip(coeff, weak))
                derivs += 1
    assert observed == [4, 8, 13, 31, 50, 115, 193, 440]
    return observed, profiles, derivs


def verify_septic_gale_types() -> int:
    gales = 0
    for z in range(5):
        for g in partitions(7 - z):
            if len(g) < 2 or (len(g) == 2 and min(g) == 1):
                continue

            def h(j: int) -> int:
                return (
                    C(7, j)
                    - sum(C(z + x, j - 1) for x in g)
                    + (len(g) - 2) * C(z, j - 1)
                    + C(z, j - 2)
                )

            delta = sum(C(z + x, 4) for x in g) - (len(g) - 2) * C(z, 4)
            assert delta == 21 - h(5) + C(z, 3)
            r = max(6, h(3) - 11)
            assert 3 * r + 5 * (21 - h(5)) - delta >= 30
            gales += 1
    return gales


def verify_nonic_bounds() -> tuple:
    # Check weight-type lower bounds for c = 126 - 6P + T - L at D = 5 and D = 4
    def c_bound(weights, D: int) -> int:
        P = sum(C(w, 2) for w in weights)
        T = sum(C(w, 3) for w in weights)
        # 3L <= sum_{i<j} w_i w_j max(0, D - w_i - w_j)
        s3 = 0
        for i in range(len(weights)):
            for j in range(i + 1, len(weights)):
                rem = D - weights[i] - weights[j]
                if rem > 0:
                    s3 += weights[i] * weights[j] * rem
        L_max = s3 // 3
        return 126 - 6 * P + T - L_max

    d5_doubles = [c_bound([2] * j + [1] * (9 - 2 * j), 5) for j in range(5)]
    d4_doubles = [c_bound([2] * j + [1] * (9 - 2 * j), 4) for j in range(5)]
    d5_triple = [c_bound([3] + [2] * j + [1] * (6 - 2 * j), 5) for j in range(4)]
    d4_triple = [c_bound([3] + [1] * 6, 4)]
    d5_quad = c_bound([4] + [1] * 5, 5)
    assert d5_doubles == [90, 90, 90, 89, 89]
    assert d4_doubles == [102, 102, 101, 100, 100]
    assert d5_triple == [88, 88, 88, 87]
    assert d4_triple == [99]
    assert d5_quad == 84

    # Check P_6(s) recurrence for 1 <= s <= 12
    b5 = [12, 20, 26, 31, 35]
    b6 = [18, 30, 39, 46, 52, 56]
    P4 = {0: 0}
    for s in range(1, 11):
        P4[s] = 7
    P5 = {0: 0}
    for s in range(1, 16):
        vals = [
            b5[t] + P4[s - 1 - t]
            for t in range(5)
            if 0 <= s - 1 - t <= C(t + 1, 2) and (s - 1 - t) in P4
        ]
        if vals:
            P5[s] = min(vals)
    P6 = {0: 0}
    for s in range(1, 13):
        vals = [
            b6[t] + P5[s - 1 - t]
            for t in range(6)
            if 0 <= s - 1 - t <= C(t + 1, 2) and (s - 1 - t) in P5
        ]
        P6[s] = min(vals)
    p6_list = [P6[s] for s in range(1, 13)]
    assert p6_list == [18, 30, 39, 46, 52, 56, 68, 76, 79, 79, 85, 89]

    # Verify P_6(s) >= 126 - c + 7s/2 for 7<=s<=12 (c=84) and 3<=s<=6 (c=99)
    for s in range(7, 13):
        assert Fraction(P6[s], 1) >= Fraction(126 - 84, 1) + Fraction(7 * s, 2)
    for s in range(3, 7):
        assert Fraction(P6[s], 1) >= Fraction(126 - 99, 1) + Fraction(7 * s, 2)

    # Verify 7s/2 + C(22-s, 2) <= 84 for 13 <= s <= 21
    large_w = [Fraction(7 * s, 2) + Fraction(C(22 - s, 2), 1) for s in range(13, 22)]
    assert large_w[0] == Fraction(163, 2)
    assert large_w[-1] == Fraction(147, 2)
    assert max(large_w) <= 84

    # Nonic global excess inequality
    assert Fraction(1, 4) - 1 + Fraction(9, 84) == -Fraction(9, 14)
    return p6_list, (min(d5_doubles + d5_triple + [d5_quad]), min(d4_doubles + d4_triple))


def colex(a: int, n: int) -> list:
    return sorted(sum(1 << u for u in t) for t in combinations(range(n), a))


def verify_decic_ferrers_and_margins() -> list:
    # Seven extremal Ferrers diagrams from the order-10 section of the manuscript
    ferrers_expected = [
        ("(2)", [2], [1, 980, 7350, 1372, 2, 9705]),
        ("(2,1^{10})", [2] + [1] * 10, [1, 1428, 14770, 3948, 12, 20159]),
        ("(4^2,1^5)", [4, 4] + [1] * 5, [1, 1288, 14595, 4606, 13, 20503]),
        ("(19,1^{18})", [19] + [1] * 18, [1, 1736, 23380, 8456, 37, 33610]),
        ("(10^3,1^{11})", [10] * 3 + [1] * 11, [1, 1772, 23660, 8820, 41, 34294]),
        ("(4^{12},1^2)", [4] * 12 + [1, 1], [1, 1584, 22695, 9872, 50, 34202]),
        ("(4,2^{21})", [4] + [2] * 21, [1, 1603, 22715, 9275, 46, 33640]),
    ]
    masks = colex(8, 10)
    layers = {j: colex(j, 10) for j in (0, 2, 4, 6, 8)}
    subs = {
        j: {m: [v for v in layers[j] if not (v & ~m)] for m in masks}
        for j in (0, 2, 4, 6, 8)
    }
    verified = []
    for label, lengths, expected in ferrers_expected:
        vals = []
        for j in (0, 2, 4, 6, 8):
            sub_j = subs[j]
            union = {
                (x, y)
                for i, sz in enumerate(lengths)
                for b in masks[:sz]
                for x in sub_j[masks[i]]
                for y in sub_j[b]
            }
            vals.append(len(union))
        total = sum(vals)
        assert vals == expected[:5] and total == expected[5], (label, vals, total, expected)
        verified.append((label, vals, total))

    F = Fraction
    assert 210 - F(37, 2) + 6750 - F(130, 3) + 800 - F(14, 15) * 171 - 7530 == F(257, 30)
    assert (F(555, 2) + F(11, 10) * 171) // 5 == 93
    assert F(14505, 2) + 380 - F(3, 2) * 45 == 7565
    m1 = min(
        7425 + 210 - F(140, 3) + 4 * h - F(14, 3) * d - 21 - 7530
        for h in range(47)
        for d in range(2)
    )
    m2 = min(
        7425 + 210 - F(140, 3) + 4 * h - F(14, 3) * d - 21 - 7530
        for h in range(47, 95)
        for d in range(46)
    )
    assert m1 == F(98, 3)
    assert m2 == F(46, 3)
    return verified


def main() -> None:
    ast_zero_float_guard(Path(__file__))
    observed, profiles, derivs = verify_uniform_and_profiles()
    gales = verify_septic_gale_types()
    p6_list, (c_d5_min, c_d4_min) = verify_nonic_bounds()
    ferrers = verify_decic_ferrers_and_margins()

    print("AST zero-float guard: PASS")
    print(f"Uniform lower-bound ceilings (3<=n<=10): {observed}")
    print(f"Multiplicity profiles (2<=n<=12): {profiles}; coefficientwise derivative comparisons: {derivs}")
    print(f"Rank-two Gale types in order 7: {gales} (all >= 30)")
    print(f"Order-9 Gale weight bounds: min c(D=5)={c_d5_min}, min c(D=4)={c_d4_min}; P_6(1..12)={p6_list}")
    print("Order-9 global excess: 1/4 - 1 + 9/84 = -9/14 (PASS)")
    print("Order-10 seven Ferrers shadows (direct union enumeration):")
    for label, vals, total in ferrers:
        print(f"  {label}: layers={vals}, total={total}")
    print("Order-10 terminal arithmetic margins: 257/30, floor=93, 7565, min_low=98/3, min_high=46/3 (PASS)")
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
