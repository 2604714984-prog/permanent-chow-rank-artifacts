import PCross
import RProduct

/-! Lemmas 81 and 82 in the order used in the manuscript.
The dimension lower bound uses the row action alone. The final section
records the two-axis dimension estimate of Lemma 13. -/
noncomputable section
namespace Paper1.Paper
open PermExit1 PermExit1.F4_0 PermExit1.F4_Chi.Kernel
open Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v} [Fintype ι]
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800

theorem diagonal_lower (L : ι → Parent K n) (hn : 3 ≤ n) (hc : completeProducts L univ) :
    (∀ i, finrank K (family Y L i) = n-1) ∧ n-1 ≤ delta L ∧ delta L ≤ Delta L := by
  let c := normalFrame L ((complete_iff (by omega) ..).mpr hc)
  have h₁ := finrank_le_finrank_of_injective (witness_inj (K := K) hn)
  have h₂ := finrank_le_finrank_of_injective (embed_inj (n := n) (K := K))
  rw [dim_zeroSum K hn] at h₁
  refine ⟨?_,h₁.trans_eq c.eY.finrank_eq,c.eY.finrank_eq.symm.le.trans
    (h₂.trans_eq c.eT.finrank_eq)⟩
  intro i
  obtain ⟨s,rfl⟩ := c.e.surjective i
  rw [← c.y,← (c.f.submoduleMap _).finrank_eq]
  exact (param (K := K) hn s).finrank_eq.symm.trans (dim_zeroSum K hn)

theorem tangent_dimensions (L : ι → Parent K n) (hn : 3 ≤ n) (hc : completeProducts L univ) :
    Delta L = n-1 ∧ delta L = n-1 ∧ Function.Bijective (includeRelations L) ∧
      finrank K ↥(⨆ i, family Y L i) = (G n-1)*(n-1) := by
  obtain ⟨hi,h₁,h₂⟩ := diagonal_lower L hn hc
  let c := normalFrame L ((complete_iff (by omega) ..).mpr hc)
  have h₃ : Delta L ≤ n-1 := c.eT.finrank_eq.symm.le.trans (upper (K := K) hn)
  have ht := le_antisymm h₃ (h₁.trans h₂)
  have hd := le_antisymm (h₂.trans h₃) h₁
  refine ⟨ht,hd,all_relations L (hd.trans ht.symm),?_⟩
  have he := (addImages (family Y L)).finrank_range_add_finrank_ker
  rw [joint,finrank_pi_fintype] at he
  simp only [hi,sum_const,card_univ,nsmul_eq_mul,← Fintype.card_congr c.e,
    sigmaCard n (by omega)] at he
  unfold delta PermExit1.F4_Chi.Kernel.Rel at hd
  rw [hd] at he
  change _ + (n-1) = G n * (n-1) at he
  rw [Nat.sub_mul,one_mul,← he,Nat.add_sub_cancel]

end Paper1.Paper

/-! The row and column estimate of Lemma 13 in the ordinary symmetric
algebra. The two fractional bounds hold for the same subspace. -/
namespace Paper1
open PermExit1 Cross Module LinearMap
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800

theorem cross_bounds {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (L : Parent K n) (n2 : 2 ≤ n) (i j : Fin n) :
    let U := axis L (Cross.one_le n2) false i
    let C := axis L (Cross.one_le n2) true j
    let h := finrank K ↥(U ⊔ C)
    let w := width L (Cross.one_le n2)
    ∃ D : Submodule K (Phi L 1 (Cross.one_le n2)),
      max (finrank K U) (finrank K C) + h ≤ finrank K D + w ∧
      3*h ≤ 2*(finrank K D + w) ∧
      (999*w ≤ 1000*h → 997*w ≤ 2000*finrank K D) ∧
      (7*w ≤ 8*h → 5*w ≤ 16*finrank K D) ∧
      (D.map (SymmetricAlgebra.ι K _)) ^ 5 *
        range (SymmetricAlgebra.ι K (Phi L 1 (Cross.one_le n2))) ≤
        ((J_0 L n2).map (symImage (SymmetricAlgebra.ι K _))) ^ 3 := by
  dsimp only
  let f := SymmetricAlgebra.ι K (Phi L 1 (Cross.one_le n2))
  have hs := Submodule.finrank_sup_add_finrank_inf_eq
    (axis L (Cross.one_le n2) false i) (axis L (Cross.one_le n2) true j)
  by_cases h : finrank K (axis L (Cross.one_le n2) true j) ≤ finrank K (axis L (Cross.one_le n2) false i)
  · obtain ⟨D, _, hd, hi⟩ := oriented L false i j n2 f
    change finrank K (axis L (Cross.one_le n2) false i) +
      finrank K ↥(axis L (Cross.one_le n2) false i ⊔ axis L (Cross.one_le n2) true j) ≤
      finrank K D + width L (Cross.one_le n2) at hd
    exact ⟨D, by omega, by omega, by omega, by omega, hi⟩
  · obtain ⟨D, _, hd, hi⟩ := oriented L true j i n2 f
    rw [sup_comm] at hd
    change finrank K (axis L (Cross.one_le n2) true j) +
      finrank K ↥(axis L (Cross.one_le n2) false i ⊔ axis L (Cross.one_le n2) true j) ≤
      finrank K D + width L (Cross.one_le n2) at hd
    exact ⟨D, by omega, by omega, by omega, by omega, hi⟩

end Paper1
