import PCore
import PermExit1.BoardRank
import PermExit1.OrdinarySquare

/-! Match coordinate partials with all homogeneous differential operators.
    The permanent and its operators use the same physical cells as in Lemma 1. -/
noncomputable section
namespace Paper1
open Finset MvPolynomial PermExit1 Module

universe u
variable {K : Type u} [Field K] {n j : ℕ}

theorem first_eq (p : Hom K n j) :
    D1 p.val = LinearMap.range (Board.first p) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact ⟨cellOp K g,act_X g p.val⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨c,rfl⟩ := firstSymbol_surj x
    change act (linear K n c).val p.val ∈ D1 p.val
    simp only [linear_apply,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,act_X]
    exact (D1 p.val).sum_mem fun g _ =>
      (D1 p.val).smul_mem _ (Submodule.subset_span ⟨g,rfl⟩)

variable [CharZero K]

set_option maxHeartbeats 1800000 in
theorem second_eq (F : Poly K n) :
    D2 F = LinearMap.range ((act.flip F).domRestrict (opSpace K n 2)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,h⟩,rfl⟩
    have e : act (X g * X h) F = pderiv g (pderiv h F) := by rw [act_mul,act_X,act_X]
    exact ⟨cellPair K g h,e⟩
  · rintro _ ⟨q,rfl⟩
    change act q.val F ∈ D2 F
    have two : (2 : K) ≠ 0 := by norm_num
    have hd : ∑ g, X g * pderiv g q.val = (2 : K) • q.val := by
      simpa using PermExit1.euler (show Hom K n 2 from q)
    rw [← inv_smul_smul₀ two q.val,← hd,map_smul,LinearMap.smul_apply,map_sum,LinearMap.sum_apply]
    refine (D2 F).smul_mem _ ((D2 F).sum_mem fun g _ => ?_)
    obtain ⟨c,hc⟩ := firstSymbol_surj (quadraticPartial g q)
    have e : pderiv g q.val = (linear K n c).val :=
      congrArg Subtype.val hc.symm
    rw [e,act_mul,act_X,linear_apply]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,act_X]
    refine (D2 F).sum_mem fun h _ => ?_
    change (pderiv g).toLinearMap (c h • pderiv h F) ∈ D2 F
    rw [map_smul]
    exact (D2 F).smul_mem _ (Submodule.subset_span ⟨(g,h),rfl⟩)

theorem perm_second_finrank (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    finrank K (D2 (target K n).val) = (n.choose 2)^2 := by
  rw [second_eq]
  change finrank K (LinearMap.range (Board.polar K n 2)) = _
  rw [(Board.coords K n 2).finrank_eq,finrank_pi,Board.card_at]

theorem perm_four_dim (K : Type u) [Field K] [CharZero K] :
    finrank K (D2 (target K 4).val) = 36 := by
  rw [perm_second_finrank]
  decide

theorem polar_rank (hn : 2 ≤ n) {p : Poly K n}
    (hp : p ∈ D2 (target K n).val) (hne : p ≠ 0) :
    (n-2)^2 ≤ finrank K (D1 p) := by
  rw [second_eq] at hp
  obtain ⟨q,rfl⟩ := hp
  let t : Hom K n (n-2) := diff hn q (target K n)
  have nz : t ≠ 0 := fun hz => hne (congrArg Subtype.val hz)
  change _ ≤ finrank K (D1 t.val)
  rw [first_eq]
  apply Board.rank_of_ann t nz
  intro a ha
  change act a (act q.val (target K n).val) = 0
  rw [← act_mul,mul_comm,act_mul,ha,map_zero]

theorem perm_four_rank {p : Poly K 4}
    (hp : p ∈ D2 (target K 4).val) (hne : p ≠ 0) : 4 ≤ finrank K (D1 p) :=
  polar_rank (n := 4) (by decide) hp hne

end Paper1
