module
public import PermAllN.Wave93B.SparseClosure

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Sparse
open Clifford
set_option maxHeartbeats 1600000

variable {K I ι : Type*} [Field K] [Fintype I] [CharZero K]
    {w : I → K} {L : I → Parent K n} {P : Finset I} {j d : ℕ}

theorem price_ideal (h : TrueTable w L) (P : Finset I) {k : ℕ} (hk : k≤n) :
    parity (fun i => sz (residualIdeal L P i) / C n i) k = price n (residual L P) k := by
  have hr (i) (hi : i≤n) : sz (residualIdeal L P i) = residual L P i := by
    rw [sz,residual_dim h P hi]
  induction k using Nat.twoStepInduction with
  | zero => exact congrArg (· / C n 0) (hr 0 hk)
  | one => exact congrArg (· / C n 1) (hr 1 hk)
  | more i ih _ =>
    rw [parity_add,ih (by omega),hr _ hk]
    rfl

variable [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (G : Pair K ι n) (e : Fin (Fintype.card ι) ≃ ι) (α β : Fin n → K)

theorem arm_actual (h : TrueTable w L) (P : Finset I) {k : ℕ} (hk : k≤n) :
    (deltaSum L P (matQ G e α β) k : ℚ) =
      (Fintype.card ι : ℚ) * seq (fun i =>
        sz (residualIdeal L P i) - rankJ G α β (residualIdeal L P) i) k := by
  unfold deltaSum seq
  rw [sum_sub_distrib,mul_sub,mul_sum,mul_sum]
  push_cast
  apply congrArg₂ (· - ·)
  · apply sum_congr rfl
    intro i hi
    rw [sz,residual_dim h P ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hk)]
  rw [sum_range_succ' (fun i => (Fintype.card ι : ℚ)*rankJ G α β (residualIdeal L P) i),
    show rankJ G α β (residualIdeal L P) 0 = 0 by rfl,mul_zero,add_zero]
  apply sum_congr rfl
  intro i hi
  rw [rankJ,incoming,mul_div_cancel₀ _ (by positivity)]
  exact physical_eq G e α β h P ((mem_range.mp hi).trans_le hk)

end Sparse
open Clifford Sparse

variable {K I ι : Type*} [Field K] [Fintype I] [CharZero K]
    {w : I → K} {L : I → Parent K n} {P : Finset I} {j d : ℕ}
variable [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (G : Pair K ι n) (e : Fin (Fintype.card ι) ≃ ι) (α β : Fin n → K)

theorem Clifford_KPlus_prefix (h : TrueTable w L) (P : Finset I) (hn : 2≤n)
    {m l : ℕ} (he : m+l=n) (ha : l=m+1 ∨ l=m+2) :
    (Fintype.card ι : ℚ) * (C n m *
      (price n (residual L P) m + price n (residual L P) l) + reserveK n m * residual L P 0) ≤
    (deltaSum L P (matQ G e α β) m : ℚ) + deltaSum L P (matQ G e α β) l := by
  have ht := Clifford_KPlus G α β _ (actual_ideal L P) hn he ha
  have hm : m≤n := by omega
  have hl : l≤n := by omega
  dsimp only at ht
  rw [price_ideal h P hm,price_ideal h P hl,
    show sz (residualIdeal L P 0) = residual L P 0 by rw [sz,residual_dim h P (Nat.zero_le n)]] at ht
  rw [arm_actual G e α β h P hm,arm_actual G e α β h P hl,← mul_add]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem Clifford_coverage (h : TrueTable w L) (P : Finset I) (hn : 2≤n)
    {m l : ℕ} (he : m+l=n) (ha : l=m+1 ∨ l=m+2)
    (hc : C n m * (price n (kept L P) m + price n (kept L P) l) +
      kappa L P (matQ G e α β) m l ≤ (a L P m : ℚ) + a L P l + reserveK n m * residual L P 0) :
    n.choose m * (2^(n-1)+n.choose m) ≤ width L m + width L l := by
  have hd : (0:ℚ) < Fintype.card ι := by positivity
  have hw := mul_le_mul_of_nonneg_left hc hd.le
  rw [mul_add,kappa,mul_div_cancel₀ _ hd.ne'] at hw
  have ht := KStar_prefix P (matQ G e α β) h hn he
  have hb := Clifford_KPlus_prefix G e α β h P hn he ha
  dsimp only at ht
  push_cast at ht
  have hu : targetCost n m ≤ (width L m:ℚ)+width L l := by
    apply le_of_mul_le_mul_left _ hd
    unfold targetCost C
    unfold C kept at hw
    unfold C at hb
    linarith only [hw,hb,ht]
  unfold targetCost C at hu
  exact_mod_cast hu


end PermAllN.Wave93B

