module
public import PermAllN.Wave93B.IdealAxes

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Clifford
set_option maxHeartbeats 1600000

variable {K ι : Type*} [Field K]

def blend (X : Fin n → Module.End K (BoardV K ι n)) (a : Fin n → K) :=
  ∑ i, a i • X i
def doubleOp (G : Pair K ι n) (a b : Fin n → K) := blend (dx G) a * blend (dy G) b

theorem blend_mem (X : Fin n → Module.End K (BoardV K ι n)) (a : Fin n → K) :
    blend X a ∈ gen X := Submodule.sum_mem _ fun i _ => (gen X).smul_mem (a i) (gen_mem X i)

theorem null_square (G : Pair K ι n) (a b : Fin n → K) :
    doubleOp G a b * doubleOp G a b = 0 := by
  have hx : blend (dx G) a ∈ (axes G).X := blend_mem _ _
  have hy : blend (dy G) b ∈ (axes G).Y := blend_mem _ _
  unfold doubleOp
  rw [mul_assoc,← mul_assoc (blend (dy G) b),← (axes G).comm _ hx _ hy,mul_assoc,
    (axes G).col _ hy,mul_zero,mul_zero]

variable [Fintype ι]
def rankJ (G : Pair K ι n) (a b : Fin n → K) (U : ℕ → Submodule K (Box n → K)) :=
  incoming fun i => im (stack ι (U i)) (doubleOp G a b) / (Fintype.card ι : ℚ)

theorem parity_scale (f g : ℕ → ℚ) (z : ℚ) {k : ℕ} (h : ∀ i≤k, f i = z*g i) :
    parity f k = z * parity g k := by
  induction k using Nat.twoStepInduction with
  | zero => exact h _ le_rfl
  | one => exact h _ le_rfl
  | more i ih _ => rw [parity_add,parity_add,ih (fun j hj => h j (by omega)),h _ le_rfl,mul_add]

theorem parity_bill (U : ℕ → Submodule K (Box n → K)) {k : ℕ} (hk : k≤n) :
    parity (bill n (fill n (fun i => stack ι (U i)))) k =
      (Fintype.card ι : ℚ) * parity (fun i => sz (U i) / C n i) k := by
  apply parity_scale
  intro i hi
  have hc := c_pos (hi.trans hk)
  rw [bill,fill,size_stack]
  field_simp

theorem seq_rank [Nonempty ι] (G : Pair K ι n) (a b : Fin n → K)
    (U : ℕ → Submodule K (Box n → K)) {k : ℕ} (hk : k≤n) :
    seq (netW n (fill n (fun i => stack ι (U i)))
      (incoming fun j => peakK (axes G) (stack ι (U j)))) k ≤
    (Fintype.card ι : ℚ) * seq (fun i => sz (U i) - rankJ G a b U i) k := by
  unfold seq
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have h := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hk
  rw [netW,fill_eq h,size_stack,mul_sub]
  apply sub_le_sub_left
  cases i with
  | zero => simp [rankJ,incoming]
  | succ i =>
    rw [rankJ,incoming,incoming,mul_div_cancel₀ _ (by positivity)]
    exact peak_ge (D:=axes G) (blend_mem _ _) (blend_mem _ _) _

end Clifford

open Clifford

theorem Clifford_KPlus {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [Nonempty ι]
    (G : Pair K ι n) (a b : Fin n → K) (U : ℕ → Submodule K (Box n → K))
    (hu : BoardIdeal U) (hn : 2≤n) {m l : ℕ} (h : m+l=n) (ha : l=m+1 ∨ l=m+2) :
    let u := fun j => sz (U j)
    let r := rankJ G a b U
    C n m * (parity (fun i => u i / C n i) m + parity (fun i => u i / C n i) l) +
      reserveK n m * u 0 ≤
      seq (fun i => u i - r i) m + seq (fun i => u i - r i) l := by
  dsimp only
  have e := suffix_nonnegative (profile (on_ideal G hu)) hn h ha
  have hm : m≤n := by omega
  have hl : l≤n := by omega
  rw [margin,parity_bill U hm,parity_bill U hl,show fill n (fun i => stack ι (U i)) 0 =
      (Fintype.card ι : ℚ)*sz (U 0) by simp [fill,C,size_stack]] at e
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < Fintype.card ι by positivity)
  linarith only [e,seq_rank G a b U hm,seq_rank G a b U hl]

end PermAllN.Wave93B

