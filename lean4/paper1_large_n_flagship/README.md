# Paper 1 — Lean 4 Formalization (All Three Main Theorems + 100-Module Supplement)

Lean 4 formalization (`v4.36.0` + `mathlib4 v4.36.0`) for **Rongyu Xu**, *The Chow Rank of the Permanent and Rigidity of First-Derivative Covers in Large Orders* ([`hexagon:2612.02828`](https://hexagonmath.org/2612.02828)).

**All three main theorems of Paper 1 (Theorems 1, 2, and 3) are completely formalized end-to-end in Lean 4** with `0` `sorry`, `0` custom axioms (`{propext, Classical.choice, Quot.sound}` only), and full `Lean.Kernel.Environment.replay`:

- **Frozen 660-module library (`lean4_exit1/`)**: proves the cover theorem first and deduces the scalar rank and uniqueness theorems (`15,345` replayed project declarations, `REPLAY|660|15382|37`). All `664` files remain byte-identical to frozen commit `bc48670b00c01858416754284bba330295bef7a1`.
- **100-module supplement ([`paper1_supplement/`](paper1_supplement/README.md))**: builds alongside `lean4_exit1/` for a **760-module combined kernel replay** (`17,094` replayed project declarations, `REPLAY|760|17134|40`, `628` public supplemental theorems). It additionally proves **Theorems 1 and 2 in the paper's independent scalar-first proof order** (`Paper1.independent_rank`, `Paper1.independent_weights`, `Paper1.aligned`), proves the exact **$n=4$ second-derivative cover minimum of 7** over every characteristic-zero field (`Paper1.exact_seven_raw`), and provides a 97-item proof map ([`PROOFS.md`](paper1_supplement/PROOFS.md), in Chinese) linking 997 source references to 874 distinct replayed declarations.

*(Note: By contrast, `lean4/paper5_alln_warmup/` and `lean4/paper5_alln_core/` belong to a separate companion manuscript—Paper 5—where only a Theorem 3 warm-up and partial analytic core are formalized in Lean 4.)*

---

## Theorem Map (Paper 1 $\leftrightarrow$ Lean 4)

| Paper 1 Result | Core Library (`lean4_exit1/PermExit1/TopLevel.lean`) | Supplement Entry (`paper1_supplement/`) | Statement Summary |
|---|---|---|---|
| **Joint Statement** | `Main_M`, `Main_W`, `Main_T` (also wrapped in [`Paper1Theorems.lean`](Paper1Theorems.lean)) | [`Paper1.Paper.statement`](paper1_supplement/RProduct.lean#L112) & [`Paper1.aligned`](paper1_supplement/PAligned.lean#L33) | Uniform thresholds before characteristic-zero field $K$, order $n$, and unrestricted finite family |
| **Theorem 1** (`thm:rank`) | `Perm86.TopLevel.Main_M` (lines 25–31) | [`Paper1.independent_rank`](paper1_supplement/PAligned.lean#L15) | $\operatorname{ChowRank}_K(\operatorname{perm}_n) = 2^{n-1}$ for every characteristic-zero field $K$ and all $n \ge N_M$ (plus Glynn upper bound for all $n \ge 2$) |
| **Theorem 2** (`thm:weighted`) | `Perm86.TopLevel.Main_W` (lines 39–45) | [`Paper1.independent_weights`](paper1_supplement/PAligned.lean#L23) & [`Paper1.Paper.weighted_iff`](paper1_supplement/RProduct.lean#L80) | Minimal-length ($2^{n-1}$) uniqueness up to Glynn's sign form with exact weight formula for all $n \ge N_W = N_M$ |
| **Theorem 3** (`thm:cover`) | `Perm86.TopLevel.Main_T` (lines 33–37) | [`Paper1Check.cover_statement`](paper1_supplement/PStatements.lean#L72) & [`Paper1.Paper.all_relations`](paper1_supplement/RProduct.lean#L104) | Unweighted first-derivative cover lower bound $2^{n-1}$ and equality rigidity (`Complete`, $\Delta = \delta = n - 1$, natural bijection of relation spaces) for all $n \ge N_T$ |
| **Section 17(4)** ($n=4$ 2nd-deriv cover) | — | [`Paper1.exact_seven_raw`](paper1_supplement/PExact.lean#L31) | Minimal length of an unrestricted second-derivative cover of $\operatorname{perm}_4$ is exactly $7$ over every characteristic-zero field (independent of $N_M, N_W, N_T$); cross-checked over $\mathbb{Q}$ by [`scripts/paper1_order_four/order_four.py`](../../scripts/paper1_order_four/order_four.py) |

- **Supplement entry guide**: [`paper1_supplement/README.md`](paper1_supplement/README.md) · [中文复验指南](paper1_supplement/README_ZH.md) · [97-item Proof Map](paper1_supplement/PROOFS.md) (in Chinese).
- **Line-by-line trusted specification audit** of the frozen 660-module library: [`STATEMENT_AUDIT.md`](STATEMENT_AUDIT.md).
- **Read-only named theorem entry points** (outside `lean4_exit1/`): [`Paper1Theorems.lean`](Paper1Theorems.lean).

---

## Quick Verification

```bash
cd lean4/paper1_large_n_flagship/lean4_exit1
lake exe cache get
lake build

# 1. Quick named check & axiom printout for Theorems 1, 2, and 3:
lake env lean ../Paper1Theorems.lean

# 2. Full 660-module frozen library kernel replay (prints REPLAY|660|15382|37):
lake env lean PermExit1/AxiomAudit.lean

# 3. Full 760-module combined supplement build, replay & index check (prints REPLAY|760|17134|40):
cd ../paper1_supplement
python -I -B verify.py --jobs 7
python -I -B check_index.py --lean-only

# 4. Standalone exact-rational order-four cross-check:
python -I -B ../../../scripts/paper1_order_four/order_four.py
```

All `664` files inside `lean4_exit1/` remain byte-identical to frozen commit `bc48670b00c01858416754284bba330295bef7a1`.
