import PermExit1.TopLevel

/-!
# Paper 1 — Named Entry Points for Theorems 1, 2, and 3

Read-only convenience wrapper outside the frozen `lean4_exit1/` archive.
Run from `lean4/paper1_large_n_flagship/lean4_exit1/`:

    lake env lean ../Paper1Theorems.lean

Maps the three main theorems of Rongyu Xu, *The Chow Rank of the Permanent
and Rigidity of First-Derivative Covers in Large Orders* (`hexagon:2612.02828v6`)
directly to `Perm86.TopLevel.Main_M`, `Main_W`, and `Main_T`.
-/

noncomputable section
namespace Paper1
open PermExit1 PermExit1.F4_0 Finset Perm86.Merge Perm86.TopLevel
open PermExit1.F4_Chi.Kernel

universe u v
variable (K : Type u) [Field K] [CharZero K] (n : ℕ)

/-- **Theorem 1** (`thm:rank`): Exact Chow rank `ChowRank_K(perm_n) = 2^(n-1)`
for every characteristic-zero field `K` and all `n ≥ N_M.{u}`. -/
theorem Theorem1_ExactChowRank (hn : N_M.{u} ≤ n) :
    RankEq K n :=
  Main_M K n hn

/-- **Theorem 2** (`thm:weighted`): Minimal-length (`2^(n-1)`) weighted uniqueness
up to Glynn's formula for every characteristic-zero field `K` and all `n ≥ N_W.{u} = N_M.{u}`. -/
theorem Theorem2_MinimalUniqueness (ι : Type v) [Fintype ι]
    (w : ι → K) (L : ι → Parent K n)
    (hn : N_W.{u} ≤ n) (len : Fintype.card ι = G n) (ht : TrueTable w L) :
    ∃ c : LineData L univ, Function.Bijective c.s ∧ ∀ i : (univ : Finset ι),
      (G n : K) * (∏ a, (c.d a : K)) * w i * (c.ρ i : K) = ∏ a, rowSign K (c.s i) a :=
  Main_W K n ι w L hn len ht

/-- **Theorem 3** (`thm:cover`): Unweighted first-derivative cover lower bound `2^(n-1)`
and equality rigidity (`Complete L univ`, `Delta L = n - 1`, `delta L = n - 1`)
for every characteristic-zero field `K` and all `n ≥ N_T.{u}`. -/
theorem Theorem3_FirstDerivativeCover (ι : Type v) [Fintype ι]
    (L : ι → Parent K n) (hn : N_T.{u} ≤ n) (cov : T0 L (T_degree n hn)) :
    G n ≤ Fintype.card ι ∧ (Fintype.card ι = G n →
      (∀ i, term (L i) ≠ 0) ∧ Complete L univ ∧ Delta L = n - 1 ∧ delta L = n - 1) :=
  Main_T K n ι L hn cov

#check @Theorem1_ExactChowRank
#print axioms Theorem1_ExactChowRank
#check @Theorem2_MinimalUniqueness
#print axioms Theorem2_MinimalUniqueness
#check @Theorem3_FirstDerivativeCover
#print axioms Theorem3_FirstDerivativeCover

end Paper1
