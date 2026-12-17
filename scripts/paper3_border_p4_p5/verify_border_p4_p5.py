#!/usr/bin/env python3
"""Standalone exact-integer verifier for the merged Border P4 & P5 manuscript.

Runs offline under `python -I -B -S verify_border_p4_p5.py` using Python standard
library only, with an AST zero-float guard and zero tautologies. Verifies all
finite combinatorial and linear-algebraic claims at n = 5 over Z / Q:
  1. Example 1 / Table 1 (star-arc calibration on 5, 10, 15, 16 pools):
       - Explicitly expands rescaled Boolean differences t^{-|A|} Delta_{A,C}(t)
         and computes exact saturated dimensions dim E_d and W_d-intersections
         for d = 2, 3, 5 over Q.
  2. Proposition 2 (double-axis subpermanent shadow / leakage bounds):
       - Exact 2-shadow profile a(0..10) = (0, 3, 5, 6, 6, 8, 9, 9, 10, 10, 10)
         and dual K_5-triangle capacity g(0..10) = (0, 0, 0, 1, 1, 2, 4, 4, 5, 7, 10).
       - Exhaustive minimization over all C(20,10) = 184,756 nondecreasing
         10-tuples giving b(32) = 59 and b(49) = 78.
  3. Table 3 (exhaustive ten-cell two-plane sieve):
       - Exhaustive enumeration over all C(25,10) = 3,268,760 ten-cell subsets T
         of the 5x5 board: 3,420 contain >= 8 rectangles across 4 orbits of sizes
         20, 1800, 1200, 400 (rectangle counts 10, 8, 9, 9).
       - On each orbit representative, tests all C(252,2) = 31,626 distinct
         5-plane pairs {U, U'} and 252 same-plane choices U = U' against Lemma 6:
         0 distinct pairs pass in every orbit; same-plane counts are 2, 0, 9, 9.
  4. Lemma 7 (100-variable graph-difference symmetry M X^t = X M^t):
       - Exact rank 100 in the 100 entries of X on the 3x3 cross (forcing X = 0).
       - Exact rank 99 (and exact 1D column-uniform nullspace) for every single
         one of the C(10,8) + C(10,9) + C(10,10) = 56 edge subsets of size >= 8.
  5. Section 4 downset counts (Proposition 3 and Theorem 1 completion):
       - All 26 labeled downward-closed subsets of Z_{>=0}^4 of size 4 split into
         4 chains, 12 mixed squares, 6 pair algebras, and 4 square-zero algebras.
       - All 18 downward-closed subsets of {0,1}^4 of size 10 split into 6 with
         degree histogram (1,4,5,0,0) and 12 with (1,4,4,1,0), every one having
         exactly 5 words of degree in {2,3}.
"""
import ast
from collections import defaultdict
from fractions import Fraction
import hashlib
from itertools import combinations, combinations_with_replacement, permutations, product
import sys


def ast_zero_float_guard():
    """Verify statically that this source file uses no floats, complex literals, or true div."""
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            if tname in ("float", "complex"):
                raise AssertionError(f"Forbidden literal type {tname} at line {node.lineno}")
        elif isinstance(node, ast.Div):
            raise AssertionError(f"Forbidden true-division '/' at line {node.lineno}")
        elif isinstance(node, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                raise AssertionError(f"Forbidden negative power at line {node.lineno}")


N = 5
CELLS = [(r, c) for r in range(N) for c in range(N)]
CELL_IDX = {cell: i for i, cell in enumerate(CELLS)}

RECTS = []
for r1, r2 in combinations(range(N), 2):
    for c1, c2 in combinations(range(N), 2):
        RECTS.append(
            (
                CELL_IDX[(r1, c1)],
                CELL_IDX[(r1, c2)],
                CELL_IDX[(r2, c1)],
                CELL_IDX[(r2, c2)],
            )
        )
RECT_MASKS = [sum(1 << i for i in rect) for rect in RECTS]


def popcount(x):
    return bin(x).count("1")


def exact_row_rank_and_basis(rows_dicts):
    """Exact Gaussian elimination over Q using Fraction (zero floats)."""
    basis = {}
    for raw_row in rows_dicts:
        row = {c: Fraction(v) for c, v in raw_row.items() if v != 0}
        while row:
            p = min(row.keys())
            if p in basis:
                factor = row[p]
                piv_row = basis[p]
                for c, pv in piv_row.items():
                    nv = row.get(c, Fraction(0)) - factor * pv
                    if nv == 0:
                        row.pop(c, None)
                    else:
                        row[c] = nv
            else:
                inv = Fraction(1, row[p])
                basis[p] = {c: v * inv for c, v in row.items()}
                break
    return len(basis), basis


def verify_star_arc_table1():
    """Verify Example 1 / Table 1 by explicitly expanding F_{B,C}(t) and Delta_{A,C}(t) in Z[t][x_ij]."""
    all_subsets = []
    for k in range(5):
        for comb in combinations((1, 2, 3, 4), k):
            all_subsets.append(comb)
    assert len(all_subsets) == 16

    pool5 = [(), (1,), (2,), (3,), (1, 2)]
    pools = [
        (5, pool5),
        (10, all_subsets[:10]),
        (15, all_subsets[:15]),
        (16, all_subsets[:16]),
    ]

    # Exact expansion of F_{B,C}(t) = prod_{j in C} (x_{0,j} + t * sum_{i in B} x_{i,j}) in Z[t][x_ij],
    # represented as dict mapping (t_deg, sorted_monomial_tuple) -> nonzero int coefficient.
    f_cache = {}

    def expand_f(B, C):
        key = (B, C)
        if key in f_cache:
            return f_cache[key]
        poly = {(0, ()): 1}
        for j in C:
            terms = [(0, (0, j))] + [(1, (i, j)) for i in B]
            nxt = defaultdict(int)
            for (td, mon), coeff in poly.items():
                for dt, cell in terms:
                    nxt[(td + dt, mon + (cell,))] += coeff
            poly = {k: v for k, v in nxt.items() if v != 0}
        # Normalize monomial tuples (already sorted by column j since C is strictly increasing)
        norm_poly = defaultdict(int)
        for (td, mon), coeff in poly.items():
            norm_poly[(td, tuple(sorted(mon)))] += coeff
        res = {k: v for k, v in norm_poly.items() if v != 0}
        f_cache[key] = res
        return res

    # Exact Boolean difference Delta_{A,C}(t) = sum_{B subseteq A} (-1)^{|A|-|B|} F_{B,C}(t) in Z[t][x_ij].
    def leading_delta_poly(A, C):
        k = len(A)
        d = len(C)
        delta = defaultdict(int)
        for r in range(k + 1):
            sign = -1 if ((k - r) % 2 == 1) else 1
            for B in combinations(A, r):
                for key, coeff in expand_f(B, C).items():
                    delta[key] += sign * coeff
        delta = {key: val for key, val in delta.items() if val != 0}
        if k > d:
            assert not delta, f"Expected Delta_{{A,C}}(t) == 0 for |A|={k} > d={d}"
            return {}
        assert delta, f"Expected nonzero Delta_{{A,C}}(t) for |A|={k} <= d={d}"
        min_t = min(td for td, _ in delta.keys())
        assert min_t == k, f"Expected t-valuation {k} for A={A}, C={C}, got {min_t}"
        return {mon: val for (td, mon), val in delta.items() if td == k}

    # Subpermanent monomial basis W_d (d = 2, 3, 5)
    def subperm_polys(d):
        out = []
        for R in combinations(range(5), d):
            for C in combinations(range(5), d):
                poly = {}
                for perm_c in permutations(C):
                    mon = tuple(sorted(zip(R, perm_c)))
                    poly[mon] = 1
                out.append(poly)
        return out

    w_polys = {d: subperm_polys(d) for d in (2, 3, 5)}
    assert len(w_polys[2]) == 100 and len(w_polys[3]) == 100 and len(w_polys[5]) == 1

    expected = {
        5: ((50, 40), (50, 10), (5, 0)),
        10: ((100, 90), (100, 50), (10, 0)),
        15: ((110, 100), (150, 100), (15, 0)),
        16: ((110, 100), (150, 100), (16, 1)),
    }

    results = {}
    for psize, pool in pools:
        row_res = []
        for d in (2, 3, 5):
            # Explicitly evaluate Delta_{A,C}(t) for EVERY A in pool (including |A|>d to verify vanishing!)
            e_vecs = []
            for A in pool:
                for C in combinations(range(5), d):
                    poly = leading_delta_poly(A, C)
                    if poly:
                        e_vecs.append(poly)
            dim_e, _ = exact_row_rank_and_basis(e_vecs)
            dim_union, _ = exact_row_rank_and_basis(e_vecs + w_polys[d])
            dim_w = len(w_polys[d])
            c_d = dim_e + dim_w - dim_union
            row_res.append((dim_e, c_d))
        row_res = tuple(row_res)
        assert row_res == expected[psize], f"Pool {psize}: got {row_res}, expected {expected[psize]}"
        results[psize] = row_res
    return results


def verify_shadow_b():
    """Verify Proposition 2 (via Lemma 5): a(0..10), dual g(0..10), b(32)=59, b(49)=78."""
    triples = list(combinations(range(5), 3))
    pairs = list(combinations(range(5), 2))
    pair_idx = {p: i for i, p in enumerate(pairs)}
    assert len(triples) == 10 and len(pairs) == 10

    tri_shadow = []
    for t in triples:
        mask = 0
        for p in combinations(t, 2):
            mask |= 1 << pair_idx[p]
        tri_shadow.append(mask)

    min_shadow = [11] * 11
    for fmask in range(1 << 10):
        u = popcount(fmask)
        smask = 0
        for i in range(10):
            if (fmask >> i) & 1:
                smask |= tri_shadow[i]
        sc = popcount(smask)
        if sc < min_shadow[u]:
            min_shadow[u] = sc

    a = tuple(min_shadow)
    assert a == (0, 3, 5, 6, 6, 8, 9, 9, 10, 10, 10), f"Unexpected a: {a}"

    g = tuple(max(v for v in range(11) if a[v] <= u) for u in range(11))
    assert g == (0, 0, 0, 1, 1, 2, 4, 4, 5, 7, 10), f"Unexpected g: {g}"

    da = [a[h] - a[h - 1] for h in range(1, 11)]
    active_levels = [(h, da[h - 1]) for h in range(1, 11) if da[h - 1] > 0]

    b_min = [101] * 101
    tuple_count = 0
    for s in combinations_with_replacement(range(11), 10):
        tuple_count += 1
        k = sum(s)
        val = 0
        for h, dh in active_levels:
            cnt = 0
            for si in s:
                if si >= h:
                    cnt += 1
            val += dh * a[cnt]
        if val < b_min[k]:
            b_min[k] = val

    assert tuple_count == 184756
    assert b_min[32] == 59, f"Expected b(32)=59, got {b_min[32]}"
    assert b_min[49] == 78, f"Expected b(49)=78, got {b_min[49]}"

    return {
        "a": a,
        "g": g,
        "tuples": tuple_count,
        "b32": b_min[32],
        "b49": b_min[49],
        "b_sha256": hashlib.sha256(repr(tuple(b_min)).encode("utf-8")).hexdigest(),
    }


def verify_ten_cell_sieve():
    """Verify Table 3: all C(25,10) = 3,268,760 ten-cell sets, 4 orbits, 31,626 pairs."""
    rows_by_pop = [[] for _ in range(6)]
    for m in range(32):
        rows_by_pop[popcount(m)].append(m)

    pair_rects = [[0] * 32 for _ in range(32)]
    for a in range(32):
        for b in range(32):
            k = popcount(a & b)
            pair_rects[a][b] = k * (k - 1) // 2

    total_ten_sets = 0
    good = []
    for p0 in range(6):
        for r0 in rows_by_pop[p0]:
            rem1 = 10 - p0
            p1_max = min(5, rem1)
            for p1 in range(max(0, rem1 - 15), p1_max + 1):
                for r1 in rows_by_pop[p1]:
                    c01 = pair_rects[r0][r1]
                    rem2 = rem1 - p1
                    p2_max = min(5, rem2)
                    for p2 in range(max(0, rem2 - 10), p2_max + 1):
                        for r2 in rows_by_pop[p2]:
                            c012 = c01 + pair_rects[r0][r2] + pair_rects[r1][r2]
                            rem3 = rem2 - p2
                            p3_max = min(5, rem3)
                            for p3 in range(max(0, rem3 - 5), p3_max + 1):
                                p4 = rem3 - p3
                                pr0_list = pair_rects[r0]
                                pr1_list = pair_rects[r1]
                                pr2_list = pair_rects[r2]
                                r4_list = rows_by_pop[p4]
                                for r3 in rows_by_pop[p3]:
                                    c0123 = c012 + pr0_list[r3] + pr1_list[r3] + pr2_list[r3]
                                    pr3_list = pair_rects[r3]
                                    total_ten_sets += len(r4_list)
                                    for r4 in r4_list:
                                        cnt = (
                                            c0123
                                            + pr0_list[r4]
                                            + pr1_list[r4]
                                            + pr2_list[r4]
                                            + pr3_list[r4]
                                        )
                                        if cnt >= 8:
                                            good.append(((r0, r1, r2, r3, r4), cnt))

    assert total_ten_sets == 3268760, f"Expected 3268760, got {total_ten_sets}"
    assert len(good) == 3420, f"Expected 3420 good ten-cell sets, got {len(good)}"

    col_maps = []
    for perm in permutations(range(N)):
        mp = [0] * 32
        for row in range(32):
            val = 0
            for c in range(N):
                if (row >> c) & 1:
                    val |= 1 << perm[c]
            mp[row] = val
        col_maps.append(mp)

    def transpose_rows(rows):
        out = [0] * N
        for c in range(N):
            val = 0
            for r in range(N):
                if (rows[r] >> c) & 1:
                    val |= 1 << r
            out[c] = val
        return tuple(out)

    def canonical(rows):
        best = None
        for base in (rows, transpose_rows(rows)):
            for mp in col_maps:
                cand = tuple(sorted(mp[x] for x in base))
                if best is None or cand < best:
                    best = cand
        return best

    orbits = defaultdict(list)
    for rows, cnt in good:
        orbits[canonical(rows)].append((rows, cnt))

    assert len(orbits) == 4, f"Expected 4 orbits, got {len(orbits)}"

    def rows_to_mask(rows):
        mask = 0
        for r, row in enumerate(rows):
            for c in range(N):
                if (row >> c) & 1:
                    mask |= 1 << (r * N + c)
        return mask

    orbit_summaries = []
    for key, members in orbits.items():
        T_mask = rows_to_mask(key)
        rects_in_T = [
            rect for rect, rm in zip(RECTS, RECT_MASKS) if (T_mask & rm) == rm
        ]
        assert all(cnt == len(rects_in_T) for _, cnt in members)

        cells = [i for i in range(25) if (T_mask >> i) & 1]
        assert len(cells) == 10
        planes = [sum(1 << i for i in comb) for comb in combinations(cells, 5)]
        assert len(planes) == 252

        diag_masks = [((1 << a) | (1 << d), (1 << b) | (1 << c)) for (a, b, c, d) in rects_in_T]

        def classify_plane_shape(u_mask):
            u_cells = [CELLS[idx] for idx in range(25) if (u_mask >> idx) & 1]
            rows_used = {r for r, _ in u_cells}
            cols_used = {c for _, c in u_cells}
            if len(rows_used) == 1 or len(cols_used) == 1:
                return "full_axis"
            if len(rows_used) == 3 and len(cols_used) == 3:
                for cr, cc in u_cells:
                    row_cnt = sum(1 for r, _ in u_cells if r == cr)
                    col_cnt = sum(1 for _, c in u_cells if c == cc)
                    if row_cnt == 3 and col_cnt == 3:
                        return "cross_3x3"
            return "other"

        same_pass = 0
        same_shapes = defaultdict(int)
        distinct_pass = 0
        max_distinct = 0
        for i, u in enumerate(planes):
            sc = 0
            for d1, d2 in diag_masks:
                if (d1 & u) and (d2 & u):
                    sc += 1
            if sc >= 8:
                same_pass += 1
                same_shapes[classify_plane_shape(u)] += 1

            for v in planes[i + 1 :]:
                j0 = u & v
                dc = 0
                for d1, d2 in diag_masks:
                    if (
                        ((d1 & j0) or ((d1 & u) == d1) or ((d1 & v) == d1))
                        and ((d2 & j0) or ((d2 & u) == d2) or ((d2 & v) == d2))
                    ):
                        dc += 1
                if dc > max_distinct:
                    max_distinct = dc
                if dc >= 8:
                    distinct_pass += 1

        row_shape = tuple(sorted((popcount(x) for x in key), reverse=True))
        orbit_summaries.append(
            {
                "orbit_size": len(members),
                "rects": len(rects_in_T),
                "row_shape": row_shape,
                "distinct_pairs": len(planes) * (len(planes) - 1) // 2,
                "distinct_pass": distinct_pass,
                "max_distinct": max_distinct,
                "same_pass": same_pass,
                "same_shapes": dict(same_shapes),
            }
        )

    order_key = {20: 0, 1800: 1, 1200: 2, 400: 3}
    orbit_summaries.sort(key=lambda d: order_key[d["orbit_size"]])

    assert [d["orbit_size"] for d in orbit_summaries] == [20, 1800, 1200, 400]
    assert [d["rects"] for d in orbit_summaries] == [10, 8, 9, 9]
    assert [d["distinct_pairs"] for d in orbit_summaries] == [31626, 31626, 31626, 31626]
    assert [d["distinct_pass"] for d in orbit_summaries] == [0, 0, 0, 0]
    assert [d["same_pass"] for d in orbit_summaries] == [2, 0, 9, 9]
    assert [d["same_shapes"] for d in orbit_summaries] == [
        {"full_axis": 2},
        {},
        {"cross_3x3": 9},
        {"cross_3x3": 9},
    ], f"Unexpected same-plane shapes: {[d['same_shapes'] for d in orbit_summaries]}"

    return {
        "total_ten_sets": total_ten_sets,
        "good_ten_sets": len(good),
        "orbits": orbit_summaries,
    }


def build_mxtsym_rows(u_cells, z_cells, rects_list):
    """Build linear equations M X^t = X M^t in the 100 unknowns X[z_idx, u_idx]."""
    u_pos = {cell: i for i, cell in enumerate(u_cells)}
    z_pos = {cell: i for i, cell in enumerate(z_cells)}
    assert len(u_cells) == 5 and len(z_cells) == 20

    def var_id(zi, ui):
        return zi * 5 + ui

    eq_rows = []
    for (r1, r2, c1, c2) in rects_list:
        m_entries = defaultdict(list)
        for p, q in (((r1, c1), (r2, c2)), ((r1, c2), (r2, c1))):
            if p in z_pos and q in u_pos:
                m_entries[z_pos[p]].append((u_pos[q], 1))
            elif q in z_pos and p in u_pos:
                m_entries[z_pos[q]].append((u_pos[p], 1))

        for z1 in range(20):
            e1 = m_entries.get(z1)
            for z2 in range(z1 + 1, 20):
                e2 = m_entries.get(z2)
                if not e1 and not e2:
                    continue
                row = defaultdict(int)
                if e1:
                    for ui, val in e1:
                        row[var_id(z2, ui)] += val
                if e2:
                    for ui, val in e2:
                        row[var_id(z1, ui)] -= val
                row = {k: v for k, v in row.items() if v != 0}
                if row:
                    eq_rows.append(row)
    return eq_rows


def verify_lemma7_ranks():
    """Verify Lemma 7: exact rank 100 on 3x3 cross and exact rank 99 on all 56 axis edge sets."""
    u_cross = [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)]
    u_cross_set = set(u_cross)
    z_cross = [cell for cell in CELLS if cell not in u_cross_set]
    cross_rects = [
        (r1, r2, c1, c2)
        for r1, r2 in combinations(range(3), 2)
        for c1, c2 in combinations(range(3), 2)
        if not (r1 >= 1 and c1 >= 1)
    ]
    assert len(cross_rects) == 8
    cross_rows = build_mxtsym_rows(u_cross, z_cross, cross_rects)
    cross_rank, _ = exact_row_rank_and_basis(cross_rows)
    assert cross_rank == 100, f"Expected cross rank 100, got {cross_rank}"

    u_axis = [(0, c) for c in range(5)]
    u_axis_set = set(u_axis)
    z_axis = [cell for cell in CELLS if cell not in u_axis_set]
    z_axis_pos = {cell: i for i, cell in enumerate(z_axis)}
    all_edges = list(combinations(range(5), 2))
    assert len(all_edges) == 10

    shift_vec = [0] * 100
    for j in range(5):
        zi = z_axis_pos[(1, j)]
        shift_vec[zi * 5 + j] = 1

    edge_subsets = []
    for k in (8, 9, 10):
        edge_subsets.extend(combinations(all_edges, k))
    assert len(edge_subsets) == 56

    for subset in edge_subsets:
        rects_sub = [(0, 1, c1, c2) for (c1, c2) in subset]
        rows = build_mxtsym_rows(u_axis, z_axis, rects_sub)
        for row in rows:
            val = sum(coeff * shift_vec[vid] for vid, coeff in row.items())
            assert val == 0
        rk, _ = exact_row_rank_and_basis(rows)
        assert rk == 99, f"Expected rank 99 for edge subset {subset}, got {rk}"

    return {
        "cross_rank": cross_rank,
        "axis_edge_sets": len(edge_subsets),
        "axis_min_rank": 99,
        "axis_max_rank": 99,
    }


def verify_downsets():
    """Verify Section 4 downset counts: 26 size-4 downsets in Z_{>=0}^4 and 18 size-10 in {0,1}^4."""
    def is_downset(s):
        for v in s:
            for i in range(4):
                if v[i] > 0:
                    pred = v[:i] + (v[i] - 1,) + v[i + 1 :]
                    if pred not in s:
                        return False
        return True

    # 1) Size-4 downsets in Z_{>=0}^4 (all entries <= 3, sum <= 3)
    cand4 = [v for v in product(range(4), repeat=4) if sum(v) <= 3]
    origin = (0, 0, 0, 0)
    others4 = [v for v in cand4 if v != origin]
    ds4 = []
    for comb in combinations(others4, 3):
        s = frozenset((origin,) + comb)
        if is_downset(s):
            ds4.append(s)
    assert len(ds4) == 26, f"Expected 26 size-4 downsets, got {len(ds4)}"

    chains = mixed_sq = pairs = sq_zero = 0
    for s in ds4:
        max_entry = max(max(v) for v in s)
        max_deg = max(sum(v) for v in s)
        if max_entry >= 3:
            chains += 1
        elif max_entry == 2:
            mixed_sq += 1
        elif max_deg == 2:
            pairs += 1
        else:
            assert max_deg == 1
            sq_zero += 1
    assert (chains, mixed_sq, pairs, sq_zero) == (4, 12, 6, 4)

    # 2) Size-10 downsets in {0,1}^4
    cube = list(product((0, 1), repeat=4))
    others10 = [v for v in cube if v != origin]
    ds10 = []
    for comb in combinations(others10, 9):
        s = frozenset((origin,) + comb)
        if is_downset(s):
            ds10.append(s)
    assert len(ds10) == 18, f"Expected 18 size-10 boolean downsets, got {len(ds10)}"
    hists = defaultdict(int)
    for s in ds10:
        h = tuple(sum(1 for v in s if sum(v) == d) for d in range(5))
        hists[h] += 1
        assert h[2] + h[3] == 5
    assert dict(hists) == {(1, 4, 5, 0, 0): 6, (1, 4, 4, 1, 0): 12}

    return {
        "ds4_total": len(ds4),
        "ds4_split": (chains, mixed_sq, pairs, sq_zero),
        "ds10_total": len(ds10),
        "ds10_hists": dict(hists),
    }


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    ast_zero_float_guard()
    t1 = verify_star_arc_table1()
    sh = verify_shadow_b()
    sv = verify_ten_cell_sieve()
    l7 = verify_lemma7_ranks()
    ds = verify_downsets()

    print("BORDER_P4_P5_ALL_EXACT_CHECKS_PASSED")
    print(f"TABLE1_STAR_ARC: {t1}")
    print(
        f"PROP2_SHADOW: a={sh['a']} g={sh['g']} tuples={sh['tuples']} "
        f"b(32)={sh['b32']} b(49)={sh['b49']} b_sha256={sh['b_sha256']}"
    )
    print(
        f"TABLE3_SIEVE: total_ten_sets={sv['total_ten_sets']} "
        f"good_ge8_rects={sv['good_ten_sets']} orbits={len(sv['orbits'])}"
    )
    for idx, o in enumerate(sv["orbits"], 1):
        print(
            f"  ORBIT_{idx}: size={o['orbit_size']} rects={o['rects']} "
            f"row_shape={o['row_shape']} distinct_pairs={o['distinct_pairs']} "
            f"distinct_pass={o['distinct_pass']} max_distinct={o['max_distinct']} "
            f"same_pass={o['same_pass']}"
        )
    print(
        f"LEMMA7_RANKS: cross_rank={l7['cross_rank']}/100 "
        f"axis_edge_sets={l7['axis_edge_sets']} "
        f"axis_rank_range=[{l7['axis_min_rank']},{l7['axis_max_rank']}]/100 "
        f"nullspace=column_uniform_shift"
    )
    print(
        f"SEC4_DOWNSETS: size4={ds['ds4_total']} split={ds['ds4_split']} "
        f"size10={ds['ds10_total']} hists={ds['ds10_hists']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
