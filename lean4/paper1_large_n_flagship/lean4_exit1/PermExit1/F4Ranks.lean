module

public import PermExit1.F4Full

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable (L : ι → Parent K n) (hn : 2 ≤ n) (D : Finset ι) (j : ℕ) (hj : j ≤ n)

def zRank := rk (readings (ordinary L hn) D j hj)
def kRank := rk ((readings (ordinary L hn) D j hj).domRestrict
  (ker (targetRead (ordinary L hn) j hj)))
def contactRank := contact (readings (ordinary L hn) D j hj) (targetRead (ordinary L hn) j hj)
def loss := rk ((targetRead (ordinary L hn) j hj).domRestrict
  (ker (readings (ordinary L hn) D j hj)))

theorem balanceRanks [CharZero K] :
    kRank L hn D j hj + contactRank L hn D j hj = zRank L hn D j hj ∧
    loss L hn D j hj + contactRank L hn D j hj = (n.choose j)^2 :=
  (readings_contact (ordinary L hn) D j hj Function.surjective_id).2

theorem z_add [CharZero K] : zRank L hn D j hj + finrank K (IF L D j hj) =
    finrank K (Op K n j) := by
  rw [← ordinary_ker D j hj L hn]
  exact finrank_range_add_finrank_ker _

theorem k_add [CharZero K] :
    kRank L hn D j hj + finrank K ↥(IP K n j hj ⊓ IF L D j hj) =
      finrank K (IP K n j hj) := by
  rw [← ordinary_ker D j hj L hn]
  exact restrict_rank_add _ (IP K n j hj)

theorem mem_IF (a : Op K n j) : a ∈ IF L D j hj ↔
    ∀ i ∈ D, act a.val (term (L i)).val = 0 := by
  simp only [IF,Submodule.mem_iInf,mem_Ann]

theorem if_anti {E : Finset ι} (h : D ⊆ E) : IF L E j hj ≤ IF L D j hj := by
  intro a ha
  exact (mem_IF L D j hj a).mpr fun i hi => (mem_IF L E j hj a).mp ha i (h hi)

theorem descend_ann [CharZero K] (F : Hom K n n) {p : ℕ} (hp : p ≤ n)
    (hjp : j ≤ p) (h : IF L D p hp ≤ Ann F p hp) : IF L D j hj ≤ Ann F j hj := by
  induction p, hjp using Nat.le_induction with
  | base => exact h
  | succ p hle ih =>
    apply ih (by omega)
    intro a ha
    rw [mem_Ann]
    have hd (g : Cell n) : pderiv g (act a.val F.val) = 0 := by
      rw [← act_X,← act_mul,mul_comm]
      apply (mem_Ann F hp (mulOp a (cellOp K g))).mp
      apply h
      rw [mem_IF]
      intro i hi
      rw [mulOp_val,mul_comm,act_mul,(mem_IF L D _ _ a).mp ha i hi,map_zero]
    have he := euler (diff (show p ≤ n by omega) a F)
    simp only [diff_val,hd,mul_zero,sum_const_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))

variable [CharZero K]

theorem loss_zero : loss L hn D j hj = 0 ↔ IF L D j hj ≤ IP K n j hj := by
  rw [loss, rk,Submodule.finrank_eq_zero,range_domRestrict,← le_bot_iff,
    Submodule.map_le_iff_le_comap]
  change ker (readings (ordinary L hn) D j hj) ≤ IP K n j hj ↔ _
  rw [ordinary_ker]
  rfl

theorem polar_inc : Pspace K n j hj ≤ Z L D j hj ↔ IF L D j hj ≤ IP K n j hj := by
  rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := IP K n j hj),
    ← (polarIdentification L D j hj).1,← (polarIdentification L D j hj).2,
    Submodule.map_le_map_iff_of_injective (polarPair K n j).injective]
  rfl

theorem polar_eq (E : Finset ι) :
    Z L E j hj = Z L D j hj ↔ IF L E j hj = IF L D j hj := by
  rw [← Subspace.dualAnnihilator_inj (W := IF L E j hj),← (polarIdentification L E j hj).1,
    ← (polarIdentification L D j hj).1]
  exact (Submodule.map_injective_of_injective (polarPair K n j).injective).eq_iff.symm

theorem p_one (K : Type u) [Field K] [CharZero K] (n : ℕ) (h : 1 ≤ n) :
    Pspace K n 1 h = ⊤ := by
  have hd := ((diff h).flip (target K n)).finrank_range_add_finrank_ker
  have hh : finrank K (Op K n 1) = n^2 := by
    change finrank K (Hom K n 1) = _
    rw [← (linear K n).finrank_eq,Module.finrank_pi]
    simp [Cell,pow_two]
  rw [(board_basis K n 1 h).2,hh,Cbin,Nat.choose_one_right] at hd
  have hz : IP K n 1 h = ⊥ := Submodule.finrank_eq_zero.mp (by
    unfold IP Ann; omega)
  apply Submodule.map_injective_of_injective (polarPair K n 1).injective
  rw [Pspace,polar_single,show Ann (target K n) 1 h = ⊥ from hz,Submodule.dualAnnihilator_bot,
    Submodule.map_top,LinearEquiv.range]

end PermExit1.F4_0

namespace PermExit1.F4_T.T
open Finset Module LinearMap PermExit1.F4_0
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {ι : Type*}

theorem contact (L : ι → Parent K n) (n3 : 3 ≤ n) (D : Finset ι)
    (p : ℕ) (hp : 2 ≤ p ∧ p < n) (hit : loss L (by omega) D p (by omega) = 0) :
    D ≠ ∅ ∧ Span L n3 D ∧ ∀ j, 1 ≤ j → ∀ hj : j ≤ p, Pspace K n j (by omega) ≤ Z L D j (by omega) := by
  have inc (j) (hj : j ≤ p) : Pspace K n j (by omega) ≤ Z L D j (by omega) :=
    (polar_inc L D _ _).mpr (descend_ann L D _ _ _ (by omega : p ≤ n) hj
      ((loss_zero L (by omega) D _ _).mp hit))
  have h := inc 1 (by omega)
  rw [p_one,top_le_iff] at h
  refine ⟨?_,h,fun j _ hj => inc j hj⟩
  rintro rfl
  simp [Z] at h
  have he := congrArg (fun S : Submodule K (Hom K n 1) => finrank K S) h
  rw [finrank_bot,finrank_top,← (linear K n).finrank_eq,Module.finrank_pi,Fintype.card_prod,
    Fintype.card_fin] at he
  exact (Nat.mul_pos (by omega : 0 < n) (by omega)).ne he

theorem start [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n) (D : Finset ι)
    (s : ℕ) (hs : 2 ≤ s ∧ s ≤ n)
    (hit : contactRank L (by omega) D s hs.2 = (n.choose s)^2)
    (eq : kRank L (by omega) univ s hs.2 = kRank L (by omega) D s hs.2) :
    Z L univ s hs.2 = Z L D s hs.2 ∧ ∀ Q : Op K n 2,
      (∀ i ∈ D, act Q.val (term (L i)).val = 0) → ∀ i, act Q.val (term (L i)).val = 0 := by
  have n2 : 2 ≤ n := by omega
  have he : IF L univ s hs.2 = IF L D s hs.2 := by
    apply Submodule.eq_of_le_of_finrank_le (if_anti L D _ _ (subset_univ D))
    have h₁ := z_add L n2 D s hs.2
    have h₂ := z_add L n2 univ s hs.2
    obtain ⟨h₃,h₄⟩ := balanceRanks L n2 univ s hs.2
    have h₅ := (balanceRanks L n2 D s hs.2).1
    omega
  refine ⟨(polar_eq L D _ _ _).mpr he,fun Q hQ i => (mem_Ann _ n2 Q).mp ?_⟩
  apply descend_ann L D 2 n2 _ hs.2 hs.1 _ ((mem_IF L D 2 n2 Q).mpr hQ)
  rw [← he]
  exact iInf₂_le i (mem_univ i)

end PermExit1.F4_T.T
