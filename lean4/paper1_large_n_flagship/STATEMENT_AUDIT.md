# Lean 4 Formal Verification Statement Audit — Paper 1 (Large-$n$ Permanent Chow Rank)

This document provides a line-by-line referee audit guide for the Lean 4 formalization of

> **Rongyu Xu**, *The Chow Rank of the Permanent and Rigidity of First-Derivative Covers in Large Orders* ([`hexagon:2612.02828`](https://hexagonmath.org/2612.02828)).

Its purpose is to let any mathematician or referee inspect the **complete trusted specification boundary**—raw polynomial definitions, differential-operator action, threshold definitions, top-level theorem statements, axiom usage, and kernel replay scope—directly from the source files without reading the 660-module proof body.

> **Companion 100-module supplement (`paper1_supplement/`)**: For the 760-module combined kernel replay (`REPLAY|760|17134|40`, `17,094` replayed project declarations), the independent scalar-first proof order (`Paper1.independent_rank`, `Paper1.independent_weights`, `Paper1.aligned`), the exact $n=4$ second-derivative cover minimum of 7 (`Paper1.exact_seven_raw`), and the 97-item proof map, see [`paper1_supplement/README.md`](paper1_supplement/README.md).

---

## 1. Repository, Toolchain, Module Census, and Kernel-Replay Scope

| Item | Verified Value | Source File |
|---|---|---|
| Public Archive | `https://github.com/2604714984-prog/permanent-chow-rank-artifacts` | `lean4/paper1_large_n_flagship/lean4_exit1/` |
| Lean 4 Toolchain | `leanprover/lean4:v4.36.0` | `lean4_exit1/lean-toolchain` |
| Mathlib Pin | `mathlib4` tag `v4.36.0` | `lean4_exit1/lakefile.toml:6-8` |
| Lake Package & Libraries | `perm_exit1` (`PermExit1`, `PermExit1P1`, `PermExit1P2`, `PermExit1P3`, `PermExit1P3C`) | `lean4_exit1/lakefile.toml` |
| Source Census | `661` `.lean` files total (`660` project library modules imported and counted in `AxiomAudit.lean` + `AxiomAudit.lean` itself) | `PermExit1/AxiomAudit.lean:700` |
| Allowed Axioms | Subset of `{propext, Classical.choice, Quot.sound}` (`0 sorry`, `0` custom axioms). All three top-level theorems (`Main_M`, `Main_W`, `Main_T`) depend on all three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). | `PermExit1/AxiomAudit.lean:695-698, 726-731` |
| Kernel Replay Scope | `Lean.Kernel.Environment.replay` checks all non-`unsafe`/non-`partial` project entries against a fresh base environment containing zero project modules; `unsafe`/`partial` helper entries are skipped by the post-replay verification loop. In the recorded replay audit (recorded replay summary: `660` modules, `15,382` project entries, `37` skipped helpers), `15,345` of `15,382` project entries passed existence, type, and universe-parameter replay verification, `37` auxiliary `unsafe`/`partial` helper entries were skipped, and none of the three top-level theorems (`Main_M`, `Main_W`, `Main_T`) transitively depend on any of those `37` helper entries. | `PermExit1/AxiomAudit.lean:701-719` |

---

## 2. One-to-One Theorem Mapping (Paper $\leftrightarrow$ Lean 4)

All three main theorems are formalized in `PermExit1/TopLevel.lean` inside `namespace Perm86.TopLevel` (and re-exported under paper-aligned names `Paper1.Theorem1_ExactChowRank`, `Paper1.Theorem2_MinimalUniqueness`, and `Paper1.Theorem3_FirstDerivativeCover` in the read-only wrapper `../Paper1Theorems.lean`) under universe-polymorphic characteristic-zero field hypotheses:

```lean
universe u v
variable (K : Type u) [Field K] [CharZero K] (n : ℕ)
```

| Manuscript Result | Lean 4 Declaration | Exact File & Lines | Mathematical Statement Formalized |
|---|---|---|---|
| **Theorem 1** (`thm:rank`, Exact Chow rank for $n \ge N_M$) | `Perm86.TopLevel.Main_M` | `PermExit1/TopLevel.lean:25-31` | For all $n \ge N_M.\{u\}$, `RankEq K n`: there exists a $2^{n-1}$-term table matching `target K n` ($\operatorname{perm}_n$, witnessed by `glynn_upper` for all $n \ge 2$), and every unrestricted $m$-term table `TrueTable T.w T.L` satisfies $2^{n-1} \le m$. |
| **Theorem 2** (`thm:weighted`, Minimal-length weighted uniqueness for $n \ge N_W = N_M$) | `Perm86.TopLevel.Main_W` | `PermExit1/TopLevel.lean:39-45` | For any finite index type `ι : Type v` with `Fintype.card ι = G n` and `TrueTable w L`, there exists `c : LineData L univ` with **bijective** sign map `Function.Bijective c.s` such that `(G n : K) * (∏ a, (c.d a : K)) * w i * (c.ρ i : K) = ∏ a, rowSign K (c.s i) a` for every `i`. |
| **Theorem 3** (`thm:cover`, First-derivative cover bound & rigidity for $n \ge N_T$) | `Perm86.TopLevel.Main_T` | `PermExit1/TopLevel.lean:33-37` | For any finite index type `ι : Type v` and family `L : ι → Parent K n` satisfying `T0 L (T_degree n hn)`, one has `G n ≤ Fintype.card ι`; at equality (`Fintype.card ι = G n`), every product `term (L i)` is nonzero, `Complete L univ` holds (`LineData` together with `Function.Bijective c.s`), and `Delta L = n - 1 ∧ delta L = n - 1`. |

### Exact Top-Level Thresholds & Theorem Signatures
- **`PermExit1/MergePlan.lean:56-59`**:
  ```lean
  def N_T := Classical.choose (eventuallyT actualPlan.{u})

  theorem N_T_spec : 3 ≤ N_T.{u} ∧ ∀ n ≥ N_T.{u}, NumericT actualPlan.{u} n :=
    Classical.choose_spec (eventuallyT actualPlan.{u})
  ```
- **`PermExit1/MergeUnweighted.lean:37-38`**:
  ```lean
  theorem T_degree (n : ℕ) (hn : N_T.{u} ≤ n) : 1 ≤ n :=
    (show 1 ≤ 3 by decide).trans (N_T_spec.1.trans hn)
  ```
- **`PermExit1/TopLevel.lean:16-45`**:
  ```lean
  def N_M := max N_T.{u} (Classical.choose (PermExit1P3.eventuallyM W.actualW.{u}))
  def N_W := N_M.{u}

  theorem N_M_spec : 3 ≤ N_M.{u} ∧ ∀ n ≥ N_M.{u}, PermExit1P3.NumericM W.actualW.{u} n := ...
  theorem N_W_spec : 3 ≤ N_W.{u} ∧ ∀ n ≥ N_W.{u}, PermExit1P3.NumericM W.actualW.{u} n := N_M_spec

  theorem Main_M (hn : N_M.{u} ≤ n) : RankEq K n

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

## 3. Complete Trusted Specification Audit (Raw Mathematical Definitions)

To verify that no hidden restriction (such as row-separation, factor distinctness, linear independence, or algebraic closure of $K$) is smuggled into any definition, inspect every trusted specification building block below:

### 3.1 Polynomial Ring, Homogeneous Spaces, Arbitrary Linear Factors, and Raw Permanent
- **`PermExit1/SharedCore.lean:18-38, 85`**:
  ```lean
  abbrev Cell (n : ℕ) := Fin n × Fin n
  abbrev Idx (n : ℕ) := Cell n →₀ ℕ
  abbrev Poly (K : Type u) [Field K] (n : ℕ) := MvPolynomial (Cell n) K
  abbrev Parent (K : Type u) (n : ℕ) := Fin n → Cell n → K

  structure Table (K : Type u) (n m : ℕ) where
    w : Fin m → K
    L : Fin m → Parent K n

  def G (n : ℕ) := 2 ^ (n - 1)
  abbrev Hom := ↥(MvPolynomial.homogeneousSubmodule (Cell n) K j)
  def opSpace : Submodule K (Poly K n) := MvPolynomial.homogeneousSubmodule (Cell n) K j
  abbrev Op := ↥(opSpace K n j)
  abbrev SigmaN (n : ℕ) := {s : Fin n → Bool // ∀ i : Fin n, i.val = 0 → s i = true}
  ```
- **`PermExit1/Products.lean:19-31, 50-84`**:
  ```lean
  def linearForm (c : Cell n → K) : Hom K n 1 :=
    ⟨∑ g, c g • X g, ...⟩

  def linear (K : Type u) [Field K] (n : ℕ) : (Cell n → K) ≃ₗ[K] Hom K n 1 where
    toFun := linearForm
    invFun p g := p.val.coeff (Finsupp.single g 1)
    ...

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
- **Explicit Glynn upper-bound witness (`PermExit1/Products.lean:294-311`)**:
  ```lean
  theorem glynn (K : Type u) [Field K] [CharZero K] (n : ℕ) (n2 : 2 ≤ n) :
      ∃ e : Fin (G n) ≃ SigmaN n, ∃ T : Table K n (G n), TrueTable T.w T.L ∧
        ∀ i, term (T.L i) = signTerm (e i) (1 : Fin n → Kˣ) false ∧
          T.w i = signWeight K (e i)

  theorem glynn_upper (K : Type u) [Field K] [CharZero K] (n : ℕ) (n2 : 2 ≤ n) :
      ∃ T : Table K n (2 ^ (n - 1)), TrueTable T.w T.L
  ```
  *Audit check*: `RankEq` itself asserts existence of a length-$G_n$ expansion and the universal lower bound $G_n \le m$ over all unrestricted `Table K n m`; `glynn` and `glynn_upper` supply the explicit Glynn polarization witness for all $n \ge 2$. Each factor `L i t : Cell n → K` is an arbitrary linear form in all $n^2$ matrix indeterminates (free mixing, repetition, proportionality, dependence, or vanishing).

### 3.2 Differential Operator Action and First-Derivative Cover (`act`, `diff`, `T0`)
- **`PermExit1/Differential.lean:26-39, 62-78, 162-172`**:
  ```lean
  def onTerms {M : Type*} [AddCommMonoid M] [Module K M] (f : Idx n → M) :
      Poly K n →ₗ[K] M :=
    (Finsupp.linearCombination K f).comp (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

  def act : Poly K n →ₗ[K] Poly K n →ₗ[K] Poly K n :=
    onTerms fun α ↦ onTerms fun β ↦
      if α ≤ β then monomial (β - α) (↑(∏ g, (β g).descFactorial (α g)) : K) else 0

  @[simp] theorem act_X (g : Cell n) (p : Poly K n) : act (X g) p = pderiv g p

  def diff (_hj : j ≤ d) : Op K n j →ₗ[K] Hom K n d →ₗ[K] Hom K n (d - j) :=
    LinearMap.mk₂ K (fun a p ↦ ⟨act a.val p.val, act_homogeneous _hj a p⟩) ...

  @[simp] theorem diff_val (hj : j ≤ d) (a : Op K n j) (p : Hom K n d) :
      (diff hj a p).val = act a.val p.val := rfl
  ```
- **First-order symbol span bridge (`PermExit1/OrdinarySquare.lean:48-49, 56-59, 69-72`)**:
  ```lean
  def cellOp (K : Type u) [Field K] (g : Cell n) : Op K n 1 := ⟨X g, isHomogeneous_X K g⟩
  def firstSymbol (a : Cell n → K) : Op K n 1 := linear K n a
  theorem firstSymbol_surj : Function.Surjective (firstSymbol (n := n) (K := K))
  theorem cellOp_sum (a : Cell n → K) : ∑ g, a g • cellOp K g = firstSymbol a
  ```
- **First-derivative cover predicate (`PermExit1/Columns.lean:121-122`)**:
  ```lean
  def T0 [Fintype ι] (L : ι → Parent K n) (hn : 1 ≤ n) : Prop :=
    range ((diff hn).flip (target K n)) ≤ ∑ i, range ((diff hn).flip (term (L i)))
  ```
  *Audit check*: Together, `firstSymbol_surj`, `cellOp_sum`, `diff_val`, and `act_X` verify that for `hn : 1 ≤ n` and degree-$n$ polynomials `target K n`, `term (L i) : Hom K n n`, `Op K n 1` is spanned by the coordinate symbols `X g` acting as Mathlib's exact partial derivative `MvPolynomial.pderiv g`. Thus `T0 L hn` states literally $\mathcal{D}_1(\operatorname{perm}_n) \subseteq \sum_{i \in \iota} \mathcal{D}_1(F_i)$.

### 3.3 Glynn Sign-Form Classification and Normalized Weight Uniqueness
- **`PermExit1/Products.lean:183-184, 243-253`**:
  ```lean
  def rowSign (K : Type u) [Field K] (s : SigmaN n) (i : Fin n) : K :=
    if s.val i then 1 else -1

  def signParent (s : SigmaN n) (d : Fin n → Kˣ) (o : Bool) : Parent K n :=
    fun j g =>
      if o then (if g.1 = j then (d g.2 : K) * rowSign K s g.2 else 0)
      else if g.2 = j then (d g.1 : K) * rowSign K s g.1 else 0

  def signTerm (s : SigmaN n) (d : Fin n → Kˣ) (o : Bool) : Hom K n n :=
    term (signParent s d o)

  theorem signTerm_apply (s : SigmaN n) (d : Fin n → Kˣ) (o : Bool) :
      (signTerm s d o).val =
        ∏ j, ∑ a, ((d a : K) * rowSign K s a) • X (if o then (j, a) else (a, j))
  ```
- **`PermExit1/F4Core.lean:47-62`**:
  ```lean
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
- **Normalized weight uniqueness (`PermExit1/F4Weight.lean:14-16, 43-44`)**:
  ```lean
  theorem weight [CharZero K] (n3 : 3 ≤ n) (d : Fin n → Kˣ) (w : SigmaN n → K) (o : Bool) :
      (∑ s, w s • signTerm s d o = target K n) ↔
        ∀ s, (G n : K) * (∏ a, (d a : K)) * w s = ∏ a, rowSign K s a
  ```
  *Audit check*: `LineData` alone packages the shared orientation `o`, shared nonzero scaling `d`, sign assignment `s`, factor permutations `π`, and factor scalars `u` multiplying to `ρ`; bijectivity `Function.Bijective c.s` onto `SigmaN n` is explicitly asserted in `Complete` (inside `Main_T`) and directly in `Main_W`.

### 3.4 Tangent and Diagonal-Action Summation Kernels (`T`, `Y`, `Delta`, `delta`)
- **`PermExit1/F4Images.lean:13-28, 63-77, 79-118`**:
  ```lean
  def T (F : Poly K n) : Submodule K (Poly K n) :=
    Submodule.span K (Set.range fun p : Cell n × Cell n => X p.1 * pderiv p.2 F)

  def total (K : Type u) [Field K] (n : ℕ) : (Fin n → K) →ₗ[K] K where
    toFun u := ∑ i, u i ...

  abbrev ZeroSum (K : Type u) [Field K] (n : ℕ) := ↥(ker (total K n))

  def diagonal (F : Poly K n) : (ZeroSum K n × ZeroSum K n) →ₗ[K] Poly K n where
    toFun p := ∑ g : Cell n, (p.1.val g.1 + p.2.val g.2) • (X g * pderiv g F) ...

  def Y (F : Poly K n) := range (diagonal F)

  def addImages [Fintype ι] (S : ι → Submodule K (Poly K n)) :
      (∀ i, ↥(S i)) →ₗ[K] Poly K n where
    toFun x := ∑ i, (x i).val ...

  abbrev Rel [Fintype ι] (S : ι → Submodule K (Poly K n)) := ↥(ker (addImages S))
  abbrev family (S : Poly K n → Submodule K (Poly K n)) (L : ι → Parent K n) :=
    fun i => S (term (L i)).val

  def Delta [Fintype ι] (L : ι → Parent K n) := finrank K (Rel (family T L))
  def delta [Fintype ι] (L : ι → Parent K n) := finrank K (Rel (family Y L))

  theorem images [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n) :
      (∀ i, family T L i = Submodule.span K {p | ∃ v : Hom K n 1,
        ∃ u ∈ range ((diff (show 1 ≤ n by omega)).flip (term (L i))), p = v.val * u.val}) ∧
      (∀ i, family Y L i = range (diagonal (term (L i)).val)) ∧
      Delta L = finrank K ↥(ker (sumT L (by omega))) ∧
      delta L = finrank K ↥(ker (sumY L (by omega)))
  ```
  *Audit check*: `images` (`ker_sumT`, `ker_sumY`, `graded_tangent`) certifies that taking the summation kernels inside the full polynomial ring `Poly K n` agrees identically with taking them inside the homogeneous degree-$n$ subspace `Hom K n n`.

---

## 4. Honest Scope Boundaries and Caveats

1. **Existential (Non-Small) Thresholds**: `N_T.{u}` and `N_M.{u} = N_W.{u} = max N_T.{u} (Classical.choose ...)` depend only on the universe level `u`—hence are **uniform across all characteristic-zero fields `K : Type u`**—but prove qualitative large-$n$ existence rather than a small explicit bound. No claim is formalized covering the remaining open finite gap $11 \le n < N_M$.
2. **Proof-Order Bridge (Paper vs. Lean 4)**: For readability, the English manuscript proves scalar-expansion Chow rank (Part I) and weighted uniqueness (Section 15) before unweighted first-derivative covers (Section 16). In Lean 4, `PermExit1/MergeUnweighted.lean` proves `derivativeCover` (lines 19–27) and the unweighted cover core `covered` (lines 40–87), which `Main_T` wraps directly (`TopLevel.lean:33-37`); `Main_M` and `Main_W` build non-circularly on that shared `covered` core via `MergeSupport.lean`, `MergeRealization.lean`, and `MergeFinish.lean` (rather than calling the `Main_T` wrapper directly).
3. **Outside Formal Scope**: The English prose exposition, worked low-order examples ($n = 3, 4$), and companion finite-order results for $3 \le n \le 10$ lie outside `lean4_exit1`.

---

## 5. Referee Reproduction Instructions (Online Setup vs. Offline Verification)

### Step A — Online Setup (Download Repository & Mathlib Cache)
```bash
git clone https://github.com/2604714984-prog/permanent-chow-rank-artifacts.git
cd permanent-chow-rank-artifacts
# Note: all 664 files inside lean4_exit1/ are byte-identical to commit bc48670b00c01858416754284bba330295bef7a1;
# staying on main additionally provides ../Paper1Theorems.lean and ../Lemma30Check.lean.
cd lean4/paper1_large_n_flagship/lean4_exit1
lake exe cache get
```

### Step B — Offline Build & Full Kernel-Replay Audit (No Network Required After Step A)
```bash
lake build
# Quick named theorem check & axiom printout for Theorems 1, 2, and 3:
lake env lean ../Paper1Theorems.lean
# Full 660-module kernel replay & axiom audit:
lake env lean PermExit1/AxiomAudit.lean
# Optional: check the tightened v6 (22 Dec 2026) Lemma 30 small-sample window hypotheses:
lake env lean ../Lemma30Check.lean
```

Successful execution of `PermExit1/AxiomAudit.lean`:
1. Verifies exact module census (`count == 660` project library modules);
2. Verifies every constant across all `660` modules uses only axioms in `{propext, Classical.choice, Quot.sound}`;
3. Runs `Lean.Kernel.Environment.replay` into a fresh base environment containing zero project modules, printing `REPLAY|660|15382|37` (`15,345` non-`unsafe`/non-`partial` project entries checked for existence, type, and universe equality; `37` auxiliary `unsafe`/`partial` helpers skipped, none in the dependency closure of `Main_M`, `Main_W`, or `Main_T`);
4. Prints the full universe-polymorphic types and exact axiom lists for `Perm86.TopLevel.Main_M`, `Perm86.TopLevel.Main_W`, and `Perm86.TopLevel.Main_T`.
