# Lean 4 Formal Verification Statement Audit — Paper 1 (Large-$n$ Permanent Chow Rank)

This document provides a line-by-line referee audit guide for the Lean 4 formalization of

> **Rongyu Xu**, *The Chow Rank of the Permanent and Rigidity of First-Derivative Covers in Large Orders* (`hexagon:2612.02828v5`).

Its purpose is to let any mathematician or referee inspect the **entire trusted specification boundary**—raw polynomial definitions, theorem statements, axiom usage, and kernel replay—in a few minutes without reading the 660-module proof body.

---

## 1. Repository, Toolchain, and Module Census

| Item | Verified Value | Source File |
|---|---|---|
| Public Archive | `https://github.com/2604714984-prog/permanent-chow-rank-artifacts` | `lean4/paper1_large_n_flagship/lean4_exit1/` |
| Lean 4 Toolchain | `leanprover/lean4:v4.36.0` | `lean4_exit1/lean-toolchain` |
| Mathlib Pin | `mathlib4` tag `v4.36.0` | `lean4_exit1/lakefile.toml` |
| Lake Package | `perm_exit1` (`PermExit1`, `PermExit1P1`, `PermExit1P2`, `PermExit1P3`, `PermExit1P3C`) | `lean4_exit1/lakefile.toml` |
| Source Census | `661` `.lean` files total (`660` project library modules verified in `AxiomAudit.lean` + `AxiomAudit.lean` itself) | `lean4_exit1/PermExit1/AxiomAudit.lean:700` |
| Allowed Axioms | Strict subset of `{propext, Classical.choice, Quot.sound}` (`0 sorry`, `0` custom axioms) | `lean4_exit1/PermExit1/AxiomAudit.lean:695-698` |
| Kernel Replay | Every non-unsafe/non-partial project constant replayed from scratch via `Lean.Kernel.Environment.replay` into a base environment containing zero project modules | `lean4_exit1/PermExit1/AxiomAudit.lean:701-719` |

---

## 2. One-to-One Theorem Mapping (Paper $\leftrightarrow$ Lean 4)

All three main theorems of the manuscript are formalized in `PermExit1/TopLevel.lean` inside `namespace Perm86.TopLevel` under universe-polymorphic characteristic-zero field hypotheses:

```lean
universe u v
variable (K : Type u) [Field K] [CharZero K] (n : ℕ)
```

| Manuscript Result | Lean 4 Declaration | Exact File & Lines | Mathematical Statement Formalized |
|---|---|---|---|
| **Theorem 1** (`thm:rank`, Exact Chow rank for $n \ge N_M$) | `Perm86.TopLevel.Main_M` | `PermExit1/TopLevel.lean:25-31` | For all $n \ge N_M.\{u\}$, `RankEq K n`: there exists a $2^{n-1}$-term Glynn expansion of `target K n` ($\operatorname{perm}_n$), and every unrestricted $m$-term expansion `TrueTable T.w T.L` satisfies $2^{n-1} \le m$. |
| **Theorem 2** (`thm:weighted`, Minimal-length weighted uniqueness for $n \ge N_W = N_M$) | `Perm86.TopLevel.Main_W` | `PermExit1/TopLevel.lean:39-45` | For any finite index type `ι : Type v` with `Fintype.card ι = G n` and `TrueTable w L`, there exists `c : LineData L univ` (global orientation `o : Bool`, row-scaling units `d : Fin n → Kˣ`, bijective sign assignment `c.s : univ → SigmaN n`, per-term slot permutations `c.π` and factor scalars `c.u` with product `c.ρ`) such that `(G n : K) * (∏ a, (c.d a : K)) * w i * (c.ρ i : K) = ∏ a, rowSign K (c.s i) a` for all `i`. |
| **Theorem 3** (`thm:cover`, First-derivative cover bound & rigidity for $n \ge N_T$) | `Perm86.TopLevel.Main_T` | `PermExit1/TopLevel.lean:33-37` | For any finite index type `ι : Type v` and family `L : ι → Parent K n` satisfying the first-derivative cover hypothesis `T0 L (T_degree n hn)`, one has `G n ≤ Fintype.card ι`; at equality (`Fintype.card ι = G n`), every product `term (L i)` is nonzero, `Complete L univ` holds (same sign-form classification via `LineData` with bijective `c.s`), and the tangent and diagonal-action summation kernels satisfy `Delta L = n - 1` and `delta L = n - 1`. |

### Exact Top-Level Signatures (`PermExit1/TopLevel.lean:16-46`)

```lean
def N_M := max N_T.{u} (Classical.choose (PermExit1P3.eventuallyM W.actualW.{u}))
def N_W := N_M.{u}

theorem Main_M (hn : N_M.{u} ≤ n) :
    RankEq K n

theorem Main_T (ι : Type v) [Fintype ι] (L : ι → Parent K n)
    (hn : N_T.{u} ≤ n) (cov : T0 L (T_degree n hn)) :
    G n ≤ Fintype.card ι ∧ (Fintype.card ι = G n →
      (∀ i, term (L i) ≠ 0) ∧ Complete L univ ∧ Delta L = n-1 ∧ delta L = n-1)

theorem Main_W (ι : Type v) [Fintype ι] (w : ι → K) (L : ι → Parent K n)
    (hn : N_W.{u} ≤ n) (len : Fintype.card ι = G n) (ht : TrueTable w L) :
    ∃ c : LineData L univ, Function.Bijective c.s ∧ ∀ i : (univ : Finset ι),
      (G n : K) * (∏ a, (c.d a : K)) * w i * (c.ρ i : K) = ∏ a, rowSign K (c.s i) a
```

---

## 3. Trusted Specification Audit (Raw Mathematical Definitions)

To verify that no hidden restriction (such as row-separation, distinctness, linear independence of factors, or algebraic closure of $K$) was smuggled into the definitions, inspect the following exact source definitions:

### 3.1 Polynomial Ring, Arbitrary Products of Linear Forms, and the Raw Permanent
- **`PermExit1/SharedCore.lean:18-27, 85`**:
  ```lean
  abbrev Cell (n : ℕ) := Fin n × Fin n
  abbrev Poly (K : Type u) [Field K] (n : ℕ) := MvPolynomial (Cell n) K
  abbrev Parent (K : Type u) (n : ℕ) := Fin n → Cell n → K

  structure Table (K : Type u) (n m : ℕ) where
    w : Fin m → K
    L : Fin m → Parent K n

  def G (n : ℕ) := 2 ^ (n - 1)
  abbrev SigmaN (n : ℕ) := {s : Fin n → Bool // ∀ i : Fin n, i.val = 0 → s i = true}
  ```
  *Audit check*: Each factor `L i t : Cell n → K` is a completely arbitrary coefficient function on all $n^2$ matrix entries (`Fin n × Fin n`). Factors may freely mix rows and columns, repeat, be proportional, linearly dependent, or zero.

- **`PermExit1/Products.lean:50-84`**:
  ```lean
  theorem linear_apply (K : Type u) [Field K] (n : ℕ) (c : Cell n → K) :
      (linear K n c).val = ∑ g, c g • X g := rfl

  def term (L : Parent K n) : Hom K n n :=
    ⟨∏ t, (linear K n (L t)).val, ...⟩

  def target (K : Type u) [Field K] (n : ℕ) : Hom K n n :=
    ⟨∑ σ : Equiv.Perm (Fin n), ∏ a, X (a, σ a), ...⟩

  def eval (w : ι → K) (L : ι → Parent K n) : Hom K n n :=
    ∑ i, w i • term (L i)

  def TrueTable (w : ι → K) (L : ι → Parent K n) : Prop :=
    PermExit1.eval w L = target K n

  def RankEq (K : Type u) [Field K] (n : ℕ) : Prop :=
    (∃ T : Table K n (G n), TrueTable T.w T.L) ∧
      ∀ (m : ℕ) (T : Table K n m), TrueTable T.w T.L → G n ≤ m
  ```
  *Audit check*: `target K n` is literally the raw multivariate permanent $\sum_{\sigma \in S_n} \prod_{a=0}^{n-1} X_{a,\sigma(a)} \in K[X_{i,j}]$. `TrueTable w L` is exact equality in `MvPolynomial (Fin n × Fin n) K`.

### 3.2 First-Derivative Cover Hypothesis (`T0`)
- **`PermExit1/Differential.lean:162-172`** & **`PermExit1/Columns.lean:121-122`**:
  ```lean
  def diff (_hj : j ≤ d) : Op K n j →ₗ[K] Hom K n d →ₗ[K] Hom K n (d - j) := ...

  def T0 [Fintype ι] (L : ι → Parent K n) (hn : 1 ≤ n) : Prop :=
    range ((diff hn).flip (target K n)) ≤ ∑ i, range ((diff hn).flip (term (L i)))
  ```
  *Audit check*: At `j = 1`, `Op K n 1` is the space of first-order constant-coefficient partial differential operators $\sum_{a,b} c_{a,b} \partial_{a,b}$, so `range ((diff hn).flip F)` is precisely the $K$-linear span $\mathcal{D}_1 F$ of first partial derivatives of $F$. `T0 L hn` states literally $\mathcal{D}_1(\operatorname{perm}_n) \subseteq \sum_{i \in \iota} \mathcal{D}_1(F_i)$.

### 3.3 Glynn Sign-Form Classification (`LineData`, `Complete`, `signTerm`)
- **`PermExit1/Products.lean:183-184, 243-253`** & **`PermExit1/F4Core.lean:47-62`**:
  ```lean
  def rowSign (K : Type u) [Field K] (s : SigmaN n) (i : Fin n) : K :=
    if s.val i then 1 else -1

  def signParent (s : SigmaN n) (d : Fin n → Kˣ) (o : Bool) : Parent K n :=
    fun j g =>
      if o then (if g.1 = j then (d g.2 : K) * rowSign K s g.2 else 0)
      else if g.2 = j then (d g.1 : K) * rowSign K s g.1 else 0

  theorem signTerm_apply (s : SigmaN n) (d : Fin n → Kˣ) (o : Bool) :
      (signTerm s d o).val =
        ∏ j, ∑ a, ((d a : K) * rowSign K s a) • X (if o then (j, a) else (a, j))

  structure LineData (L : ι → Parent K n) (D : Finset ι) where
    o : Bool
    d : Fin n → Kˣ
    s : D → SigmaN n
    ρ : D → Kˣ
    π : D → Equiv.Perm (Fin n)
    u : D → Fin n → Kˣ
    eq : ∀ i : D, term (L i) = (ρ i : K) • signTerm (s i) d o
    slots : ∀ (i : D) j, linear K n (L i (π i j)) =
      (u i j : K) • linear K n (signParent (s i) d o j)
    scale : ∀ i, ∏ j, u i j = ρ i

  def Complete (L : ι → Parent K n) (D : Finset ι) : Prop :=
    ∃ c : LineData L D, Function.Bijective c.s
  ```
  *Audit check*: `o : Bool` encodes the global matrix transpose choice (rows vs. columns); `d : Fin n → Kˣ` is the shared nonzero scaling across rows (or columns); `s : D → SigmaN n` is bijective onto the $2^{n-1}$ normalized sign vectors with first coordinate $+1$; `slots` and `scale` recover individual factor-level equality up to slot permutation `π i` and nonzero scalars `u i j` multiplying to `ρ i`.

### 3.4 Tangent and Diagonal-Action Summation Kernels (`Delta`, `delta`)
- **`PermExit1/F4Images.lean:13-28, 63-77`**:
  ```lean
  def T (F : Poly K n) : Submodule K (Poly K n) :=
    Submodule.span K (Set.range fun p : Cell n × Cell n => X p.1 * pderiv p.2 F)

  abbrev ZeroSum (K : Type u) [Field K] (n : ℕ) := ↥(ker (total K n))

  def diagonal (F : Poly K n) : (ZeroSum K n × ZeroSum K n) →ₗ[K] Poly K n where
    toFun p := ∑ g : Cell n, (p.1.val g.1 + p.2.val g.2) • (X g * pderiv g F)

  def Y (F : Poly K n) := range (diagonal F)

  def addImages [Fintype ι] (S : ι → Submodule K (Poly K n)) :
      (∀ i, ↥(S i)) →ₗ[K] Poly K n where
    toFun x := ∑ i, (x i).val

  abbrev Rel [Fintype ι] (S : ι → Submodule K (Poly K n)) := ↥(ker (addImages S))
  abbrev family (S : Poly K n → Submodule K (Poly K n)) (L : ι → Parent K n) :=
    fun i => S (term (L i)).val

  def Delta [Fintype ι] (L : ι → Parent K n) := finrank K (Rel (family T L))
  def delta [Fintype ι] (L : ι → Parent K n) := finrank K (Rel (family Y L))
  ```
  *Audit check*: `T F` is the $\mathfrak{gl}_{n^2}$-tangent space $\operatorname{span}_K\{X_{p_1} \partial_{p_2} F\}$, and `Y F` is the trace-zero row/column diagonal-action subspace. `Delta L` and `delta L` are the exact $K$-vector-space dimensions of the kernels of the summation maps $\bigoplus_i T(F_i) \to K[X]$ and $\bigoplus_i Y(F_i) \to K[X]$.

---

## 4. Honest Scope Boundaries and Caveats

1. **Existential (Non-Small) Thresholds**: `N_M.{u}` and `N_W.{u} = N_M.{u}` are defined via `max N_T.{u} (Classical.choose (PermExit1P3.eventuallyM W.actualW.{u}))`. Each threshold depends only on the universe level `u`—hence is **uniform across all characteristic-zero fields `K : Type u`**—but the formalization proves qualitative existence of a large-$n$ threshold rather than a small explicit bound. No claim is formalized covering the remaining finite gap $11 \le n < N_M$.
2. **Proof-Order Bridge (Paper vs. Lean 4)**: For mathematical readability, the English manuscript proves scalar-expansion Chow rank (Part I) and weighted uniqueness (Section 15) before unweighted first-derivative covers (Section 16). In Lean 4, `PermExit1/MergeUnweighted.lean` establishes unweighted cover rigidity `Main_T` first ($N_T$) and then specializes it non-circularly via `derivativeCover` (`MergeUnweighted.lean:19`) to scalar expansions `TrueTable w L`, obtaining `Main_M` and `Main_W` with $N_M = N_W \ge N_T$.
3. **Outside Formal Scope**: The English prose exposition, historical remarks, worked low-order examples ($n = 3, 4$), and companion finite-order results for $3 \le n \le 10$ are outside the `lean4_exit1` archive.

---

## 5. Offline Referee Reproduction Instructions

To independently rebuild the library, verify the axiom audit (`0 sorry`, only `{propext, Classical.choice, Quot.sound}`), and run the full 660-module kernel replay on Linux, macOS, or Windows (with `elan` / Lean 4 installed):

```bash
git clone https://github.com/2604714984-prog/permanent-chow-rank-artifacts.git
cd permanent-chow-rank-artifacts/lean4/paper1_large_n_flagship/lean4_exit1
lake exe cache get
lake build
lake env lean PermExit1/AxiomAudit.lean
```

Successful execution of `PermExit1/AxiomAudit.lean`:
1. Verifies exact module census (`count == 660` project library modules);
2. Verifies every constant across all 660 modules uses only axioms from `{propext, Classical.choice, Quot.sound}`;
3. Replays all project declarations from scratch through `Lean.Kernel.Environment.replay` into a fresh base environment containing zero project modules, printing `REPLAY|660|<entries>|<skipped_helpers>`;
4. Outputs the full universe-polymorphic types and exact axiom lists for `Perm86.TopLevel.Main_M`, `Perm86.TopLevel.Main_W`, and `Perm86.TopLevel.Main_T`.
