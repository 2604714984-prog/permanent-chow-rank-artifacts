# Paper 1 — Lean 4 Formalization (All Three Main Theorems: Theorems 1, 2, and 3)

Lean 4 formalization (`v4.36.0` + `mathlib4 v4.36.0`) for **Rongyu Xu**, *The Chow Rank of the Permanent and Rigidity of First-Derivative Covers in Large Orders* ([`hexagon:2612.02828v6`](https://hexagonmath.org/2612.02828)).

**All three main theorems of Paper 1 (Theorems 1, 2, and 3) are completely formalized end-to-end in Lean 4** inside `lean4_exit1/PermExit1/TopLevel.lean` with `0` `sorry`, `0` custom axioms (`{propext, Classical.choice, Quot.sound}` only), and full `Lean.Kernel.Environment.replay` (`15,345/15,345` non-`unsafe`/non-`partial` project constants verified across `660` modules).

*(Note: By contrast, `lean4/paper5_alln_warmup/` and `lean4/paper5_alln_core/` belong to a separate companion manuscript—Paper 5—where only a Theorem 3 warm-up and partial analytic core are formalized in Lean 4.)*

---

## Theorem Map (Paper 1 $\leftrightarrow$ Lean 4)

| Paper 1 Result | Named Wrapper (`Paper1Theorems.lean`) | Core Declaration (`lean4_exit1/PermExit1/TopLevel.lean`) | Statement Summary |
|---|---|---|---|
| **Theorem 1** (`thm:rank`) | `Paper1.Theorem1_ExactChowRank` | `Perm86.TopLevel.Main_M` (lines 25–31) | $\operatorname{ChowRank}_K(\operatorname{perm}_n) = 2^{n-1}$ (`RankEq K n`) for every characteristic-zero field $K$ and all $n \ge N_M.\{u\}$ |
| **Theorem 2** (`thm:weighted`) | `Paper1.Theorem2_MinimalUniqueness` | `Perm86.TopLevel.Main_W` (lines 39–45) | Minimal-length ($2^{n-1}$) uniqueness up to Glynn's formula (`LineData` with bijective sign map and exact weights) for all $n \ge N_W.\{u\} = N_M.\{u\}$ |
| **Theorem 3** (`thm:cover`) | `Paper1.Theorem3_FirstDerivativeCover` | `Perm86.TopLevel.Main_T` (lines 33–37) | Unweighted first-derivative cover lower bound $2^{n-1}$ and equality rigidity (`Complete`, $\Delta = \delta = n - 1$) for all $n \ge N_T.\{u\}$ |

- **Line-by-line trusted specification audit** (raw polynomial ring, unrestricted linear factors, permanent, differential action, Glynn classification, and exact thresholds): [`STATEMENT_AUDIT.md`](STATEMENT_AUDIT.md).
- **Read-only named theorem entry points** (outside the frozen `lean4_exit1/` tree): [`Paper1Theorems.lean`](Paper1Theorems.lean).
- **Optional v6 Lemma 30 window check** (tightened small-sample hypotheses from 22 Dec 2026): [`Lemma30Check.lean`](Lemma30Check.lean).

---

## Quick Verification

```bash
cd lean4/paper1_large_n_flagship/lean4_exit1
lake exe cache get
lake build

# 1. Quick named check & axiom printout for Theorems 1, 2, and 3:
lake env lean ../Paper1Theorems.lean

# 2. Full 660-module kernel replay & axiom audit (prints REPLAY|660|15382|37):
lake env lean PermExit1/AxiomAudit.lean

# 3. Optional v6 Lemma 30 small-sample window check:
lake env lean ../Lemma30Check.lean
```

All `664` files inside `lean4_exit1/` remain byte-identical to frozen commit `bc48670b00c01858416754284bba330295bef7a1`.
