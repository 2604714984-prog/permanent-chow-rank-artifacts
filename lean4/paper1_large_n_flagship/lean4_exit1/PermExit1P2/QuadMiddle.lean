module

public import PermExit1P2.QuadHeavy

@[expose] public section
noncomputable section
namespace Perm86.P2.Quad
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {src : P2NumericInterface} {e : EndPlan src}

variable {U : Flags n} {ξ : Fin n → ℝ} {J : Space K n 2} {I : Finset (Edge n)}

theorem sizeAlternative (D : ℝ) (hd : 0 < D)
    (z : ∑ i ∈ U, max (ξ i) 0 = (U.card:ℝ)) :
    U.card/2 ≤ ∑ i ∈ heavy U ξ D, ξ i ∨ U.card/(16*D) ≤ ((middle U ξ D).card:ℝ) := by
  have h : ∑ i ∈ U, max (ξ i) 0 ≤ ∑ i ∈ U,
      ((if 4*D < ξ i then ξ i else 0)+(if 1/4 ≤ ξ i ∧ ξ i ≤ 4*D then 4*D else 0)+1/4) := by
    apply sum_le_sum
    intro i _
    split_ifs with h k l <;> apply max_le <;> grind
  rw [z,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at h
  unfold heavy middle
  rw [div_le_iff₀ (by positivity : 0 < 16*D)]
  by_cases a : U.card/2 ≤ ∑ i ∈ U.filter fun i => 4*D < ξ i, ξ i
  · exact Or.inl a
  exact Or.inr (by linarith)

theorem middleWeight (v : ranks J U e) (g : greedy J U ξ I) (hu : 0 < (U.card:ℝ))
    (h : U.card/(16*e.quadratic.cut) ≤ ((middle U ξ e.quadratic.cut).card:ℝ)) :
    e.quadratic.γ*U.card^2 < ∑ A ∈ I, weight ξ A := by
  let M := middle U ξ e.quadratic.cut
  have sub : M ⊆ U := filter_subset _ _
  have p : inside M ⊆ (inside U).filter (fun A => 1/4 < weight ξ A) := by
    intro A ha
    have m : A.val ⊆ M := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,m.trans sub⟩,?_⟩
    have a : ∑ _i ∈ A.val, (1/4:ℝ) ≤ weight ξ A :=
      sum_le_sum fun i hi => (mem_filter.mp (m hi)).2.1
    rw [sum_const,nsmul_eq_mul,A.property] at a
    push_cast at a
    linarith
  have a := (v.2 M sub h).trans (rankMono J p)
  rw [g.2.2.2 _ (by norm_num)] at a
  have b : (∑ _A ∈ I.filter (fun A => 1/4 < weight ξ A), (1/4:ℝ)) ≤ ∑ A ∈ I, weight ξ A :=
    (sum_le_sum (fun A hA => (mem_filter.mp hA).2.le)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A hA _ => (g.2.2.1 A hA).le)
  rw [sum_const,nsmul_eq_mul] at b
  have dp := cutPositive e
  have eq := lt_of_lt_of_le e.interior.2.2.2 (min_le_right _ _)
  have f := mul_lt_mul_of_pos_right eq (sq_pos_of_pos hu)
  have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (sq_nonneg (sam/2))
  have f' : e.quadratic.γ*U.card^2 < (sam/2)^2*((U.card:ℝ)/(16*e.quadratic.cut))^2/256 :=
    f.trans_eq (by field_simp)
  change _ ≤ (sam/2)^2*(M.card:ℝ)^2 at d
  linarith only [a,b,f',d,show 0 ≤ (sam/2)^2*(M.card:ℝ)^2 by positivity]

