#!/usr/bin/env python3
"""Standalone exact-integer verification for Paper 4, Lemma 1 (Cubic faithfulness).

Verifies both integer-matrix full-rank assertions over Q/Z with zero floating-point
arithmetic (Python standard library only, no external files or solvers):
  1. Base case n = 3: the 220 x 1000 integer matrix expanding the 220 degree-3
     monomials in the 10 coefficients of a generic ternary split cubic
     (sum a_r y_r)(sum b_r y_r)(sum c_r y_r) into the 1000 degree-(3,3,3)
     monomials in (a, b, c) decomposes into 55 multidegree blocks of total
     degree 9 in (y_0, y_1, y_2) and has exact row rank 220 over Q/Z.
  2. Degree-raising step (n-1 -> n, n >= 4): the 1000 x 2160 integer incidence
     matrix expanding shared-factor triples (L g_1) otimes (L g_2) otimes (L g_3)
     in (S^3 K^3)^{otimes 3} (L in K^3, g_i in S^2 K^3) decomposes into the same
     55 multidegree blocks and has exact row rank 1000 over Q/Z.
"""
import ast
from collections import defaultdict
from fractions import Fraction
import hashlib
from itertools import combinations_with_replacement, permutations, product
import sys


def ast_zero_float_guard():
    """Verify statically that this script contains zero float/complex literals or '/' true-division."""
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise AssertionError(f"Forbidden literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id in ("float", "complex", "Decimal"):
            raise AssertionError(f"Forbidden type {node.id} at line {node.lineno}")
        if isinstance(node, ast.Div):
            raise AssertionError(f"Forbidden true-division '/' at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                raise AssertionError(f"Forbidden negative power at line {node.lineno}")


def basis_monomials(deg):
    """Sorted degree-deg words in {0, 1, 2}."""
    return list(combinations_with_replacement((0, 1, 2), deg))


def multideg(word):
    return (word.count(0), word.count(1), word.count(2))


def add_mdeg(*mdegs):
    return (
        sum(m[0] for m in mdegs),
        sum(m[1] for m in mdegs),
        sum(m[2] for m in mdegs),
    )


def exact_row_rank_sparse(rows_dicts):
    """Exact Gaussian elimination over Q using Fraction (zero floats).

    Returns (rank, pivot_cols_sorted).
    """
    basis = {}  # pivot_col -> dict(col -> Fraction), normalized so row[pivot_col] == 1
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
    return len(basis), sorted(basis.keys())


def verify_base_case_n3():
    """Verify the 220 x 1000 integer matrix has exact full row rank 220 across 55 blocks."""
    b3 = basis_monomials(3)
    assert len(b3) == 10
    b3_idx = {w: i for i, w in enumerate(b3)}

    # For each y-monomial mu in B_3, C_mu(a,b,c) = sum of a_{p} b_{q} c_{r}
    # over distinct permutations (p,q,r) of mu.
    c_terms = {}
    for mu in b3:
        c_terms[mu] = sorted(set(permutations(mu)))

    # 220 unordered triples of B_3 (rows)
    row_keys = list(combinations_with_replacement(b3, 3))
    assert len(row_keys) == 220

    # Group rows by total (y_0, y_1, y_2)-multidegree of degree 9
    blocks_rows = defaultdict(list)
    col_id_map = {}
    for w_a, w_b, w_c in product(b3, repeat=3):
        col_id_map[(w_a, w_b, w_c)] = len(col_id_map)
    assert len(col_id_map) == 1000

    blocks_cols_seen = defaultdict(set)
    for mu1, mu2, mu3 in row_keys:
        mdeg = add_mdeg(multideg(mu1), multideg(mu2), multideg(mu3))
        coeffs = defaultdict(int)
        for p1, q1, r1 in c_terms[mu1]:
            for p2, q2, r2 in c_terms[mu2]:
                for p3, q3, r3 in c_terms[mu3]:
                    wa = tuple(sorted((p1, p2, p3)))
                    wb = tuple(sorted((q1, q2, q3)))
                    wc = tuple(sorted((r1, r2, r3)))
                    cid = col_id_map[(wa, wb, wc)]
                    coeffs[cid] += 1
                    blocks_cols_seen[mdeg].add(cid)
        blocks_rows[mdeg].append(dict(coeffs))

    # All 55 compositions of 9 into 3 nonnegative integers must occur
    all_mdegs = sorted(
        (d0, d1, 9 - d0 - d1)
        for d0 in range(10)
        for d1 in range(10 - d0)
    )
    assert len(all_mdegs) == 55
    assert sorted(blocks_rows.keys()) == all_mdegs

    # Confirm column sets across different multidegree blocks are pairwise disjoint
    seen_all_cols = set()
    for md in all_mdegs:
        assert seen_all_cols.isdisjoint(blocks_cols_seen[md])
        seen_all_cols.update(blocks_cols_seen[md])

    total_rows = 0
    total_rank = 0
    block_sig = []
    for md in all_mdegs:
        rlist = blocks_rows[md]
        rk, pivots = exact_row_rank_sparse(rlist)
        assert rk == len(rlist), f"Rank deficiency at base block {md}: {rk} < {len(rlist)}"
        total_rows += len(rlist)
        total_rank += rk
        block_sig.append((md, len(rlist), len(blocks_cols_seen[md]), rk, tuple(pivots)))

    assert total_rows == 220
    assert total_rank == 220
    sig_hash = hashlib.sha256(repr(block_sig).encode("utf-8")).hexdigest()
    return {
        "rows": total_rows,
        "cols": len(col_id_map),
        "active_cols": len(seen_all_cols),
        "blocks": len(all_mdegs),
        "rank": total_rank,
        "max_block_rows": max(len(blocks_rows[md]) for md in all_mdegs),
        "max_block_cols": max(len(blocks_cols_seen[md]) for md in all_mdegs),
        "pivot_sha256": sig_hash,
    }


def verify_degree_raising():
    """Verify the 1000 x 2160 shared-factor incidence matrix has exact full row rank 1000."""
    b3 = basis_monomials(3)
    b2 = basis_monomials(2)
    assert len(b3) == 10 and len(b2) == 6

    # Rows: 1000 ordered triples (mu1, mu2, mu3) in B_3^3
    row_keys = list(product(b3, repeat=3))
    assert len(row_keys) == 1000

    # Columns: 10 degree-3 monomials in lambda = (lam_0, lam_1, lam_2)
    # times 6^3 = 216 triples (nu1, nu2, nu3) in B_2^3 => 2160 columns.
    col_id_map = {}
    for lam_mon in b3:
        for nu1, nu2, nu3 in product(b2, repeat=3):
            col_id_map[(lam_mon, nu1, nu2, nu3)] = len(col_id_map)
    assert len(col_id_map) == 2160

    # For each row (mu1, mu2, mu3) and each choice (r1, r2, r3) in {0,1,2}^3
    # where r_t occurs in mu_t, removing one copy of r_t from mu_t leaves nu_t in B_2,
    # contributing +1 to column (sorted(r1,r2,r3), nu1, nu2, nu3).
    # Wait: verify multiplicity!
    # In (sum_r lam_r y_r) * (sum_{nu in B_2} g_{1,nu} y^nu), the coefficient of y^{mu1}
    # is sum_{r in set(mu1)} lam_r * g_{1, mu1 \ {r}}. Each distinct r in mu1 appears ONCE!
    blocks_rows = defaultdict(list)
    blocks_cols_seen = defaultdict(set)

    # Precompute for each mu in B_3 the list of (r, nu_remaining)
    splits = {}
    for mu in b3:
        lst = []
        for r in sorted(set(mu)):
            rem = list(mu)
            rem.remove(r)
            lst.append((r, tuple(rem)))
        splits[mu] = lst

    for mu1, mu2, mu3 in row_keys:
        mdeg = add_mdeg(multideg(mu1), multideg(mu2), multideg(mu3))
        coeffs = defaultdict(int)
        for r1, nu1 in splits[mu1]:
            for r2, nu2 in splits[mu2]:
                for r3, nu3 in splits[mu3]:
                    lam_mon = tuple(sorted((r1, r2, r3)))
                    cid = col_id_map[(lam_mon, nu1, nu2, nu3)]
                    coeffs[cid] += 1
                    blocks_cols_seen[mdeg].add(cid)
        blocks_rows[mdeg].append(dict(coeffs))

    all_mdegs = sorted(
        (d0, d1, 9 - d0 - d1)
        for d0 in range(10)
        for d1 in range(10 - d0)
    )
    assert len(all_mdegs) == 55
    assert sorted(blocks_rows.keys()) == all_mdegs

    seen_all_cols = set()
    for md in all_mdegs:
        assert seen_all_cols.isdisjoint(blocks_cols_seen[md])
        seen_all_cols.update(blocks_cols_seen[md])
    assert len(seen_all_cols) == 2160

    total_rows = 0
    total_rank = 0
    block_sig = []
    for md in all_mdegs:
        rlist = blocks_rows[md]
        rk, pivots = exact_row_rank_sparse(rlist)
        assert rk == len(rlist), f"Rank deficiency at raising block {md}: {rk} < {len(rlist)}"
        total_rows += len(rlist)
        total_rank += rk
        block_sig.append((md, len(rlist), len(blocks_cols_seen[md]), rk, tuple(pivots)))

    assert total_rows == 1000
    assert total_rank == 1000
    sig_hash = hashlib.sha256(repr(block_sig).encode("utf-8")).hexdigest()
    return {
        "rows": total_rows,
        "cols": len(col_id_map),
        "active_cols": len(seen_all_cols),
        "blocks": len(all_mdegs),
        "rank": total_rank,
        "max_block_rows": max(len(blocks_rows[md]) for md in all_mdegs),
        "max_block_cols": max(len(blocks_cols_seen[md]) for md in all_mdegs),
        "pivot_sha256": sig_hash,
    }


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    ast_zero_float_guard()
    base = verify_base_case_n3()
    raising = verify_degree_raising()
    print("PAPER4_LEMMA1_VERIFICATION=PASS")
    print(
        f"BASE_N3: rows={base['rows']} cols={base['cols']} "
        f"active_cols={base['active_cols']} blocks={base['blocks']} "
        f"exact_rank={base['rank']} max_block=({base['max_block_rows']}x{base['max_block_cols']}) "
        f"pivot_sha256={base['pivot_sha256']}"
    )
    print(
        f"RAISING_SHARED_FACTOR: rows={raising['rows']} cols={raising['cols']} "
        f"active_cols={raising['active_cols']} blocks={raising['blocks']} "
        f"exact_rank={raising['rank']} max_block=({raising['max_block_rows']}x{raising['max_block_cols']}) "
        f"pivot_sha256={raising['pivot_sha256']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
