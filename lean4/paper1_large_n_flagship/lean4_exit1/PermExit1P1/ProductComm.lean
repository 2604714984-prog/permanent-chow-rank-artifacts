module

public import PermExit1P1.OpCap

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N d : ℕ} {T : Op N} {B : ℝ}

def cubicCost (B : ℝ) :=
  let b := 2*(1+B)
  2*(2*(2*(1+b)+4*b*b)+4*(4*b*b)*b)

theorem OperatorCap.cubicBound (h : OperatorCap T B) :
    OperatorCap (cubic T) (cubicCost B) := by
  have hi : OperatorCap (1 : Op N) 1 := identityCap
  have hr := hi.add h.neg
  rw [cubic,sub_eq_add_neg,pow_succ _ 2,pow_two]
  exact ((hi.add hr).add (hr.mul hr)).add ((hr.mul hr).mul hr)

def slotsCost : ℕ → ℝ
  | 0 => 0
  | d+1 => 6*((d:ℝ)+1)*(1+slotsCost d)

theorem slotsNonneg (d : ℕ) : 0 ≤ slotsCost d := by
  induction d with
  | zero => simp [slotsCost]
  | succ d ih => rw [slotsCost];positivity

open SpectralData in
theorem slotSplit (T : Op N) (x : Board N → ℂ) (d : ℕ) :
    ∑ a : Slice N (d+1), energy (bracket T a *ᵥ x) ≤
      ∑ b : Slice N d, ∑ i : Fin N,
        energy ((comm T i * raiseSet b.val + raiseSet {i} * bracket T b) *ᵥ x) := by
  let F (p : Slice N d × Fin N) :=
    energy ((comm T p.2 * raiseSet p.1.val + raiseSet {p.2} * bracket T p.1) *ᵥ x)
  have ex (a : Slice N (d+1)) : ∃ i, i ∈ a.val :=
    card_pos.mp (by rw [a.property];omega)
  let i (a : Slice N (d+1)) := (ex a).choose
  have hi (a) : i a ∈ a.val := (ex a).choose_spec
  let b (a : Slice N (d+1)) : Slice N d :=
    ⟨a.val.erase (i a), by rw [card_erase_of_mem (hi a),a.property,Nat.add_sub_cancel]⟩
  let p (a : Slice N (d+1)) := (b a,i a)
  have eq (a) : {(p a).2} ∪ (p a).1.val = a.val := by
    exact (singleton_union ..).trans (insert_erase (hi a))
  have inj : Function.Injective p := by
    intro a a' e
    exact Subtype.ext (by rw [← eq a,← eq a',e])
  have he (a) : raiseSet {i a} * raiseSet (b a).val = raiseSet a.val := by
    rw [composeRaise,ite_eq_left (by simp [b]),show {i a} ∪ (b a).val = a.val from eq a]
  have hh (a) : bracket T a = comm T (i a) * raiseSet (b a).val +
      raiseSet {i a} * bracket T (b a) := by
    rw [bracket,comm,bracket,sub_mul,mul_sub,Matrix.mul_assoc,he]
    simp only [← Matrix.mul_assoc,he]
    abel
  change _ ≤ ∑ b, ∑ i, F (b,i)
  rw [← Fintype.sum_prod_type F]
  calc
    _ = ∑ a, F (p a) := sum_congr rfl fun a _ => by rw [hh]
    _ ≤ _ := by
      rw [← sum_image inj.injOn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => energyNonneg _

open SpectralData in
theorem OperatorCap.slots (h : OperatorCap T B) (hn : 0 < N) (hd : 3*d ≤ 2*N)
    (x : Board N → ℂ) :
    ∑ a : Slice N d, energy (bracket T a *ᵥ x) ≤
      (N.choose d:ℝ) * (slotsCost d * B * energy x / (N:ℝ)^2) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hb := h.1
  have hx := energyNonneg x
  induction d with
  | zero =>
    have eq (a : Slice N 0) : raiseSet a.val = 1 := by
      ext X Y
      rw [Matrix.one_apply]
      simp [raiseSet,card_eq_zero.mp a.property]
    simp [bracket,eq,energyZero,slotsCost]
  | succ d ih =>
    have ih' := ih (by omega)
    have he (b : Slice N d) :
        ∑ i : Fin N, energy ((comm T i * raiseSet b.val +
          raiseSet {i} * bracket T b) *ᵥ x) ≤
        2*(B*energy x/N + N*energy (bracket T b *ᵥ x)) := by
      simp only [add_mulVec,← mulVec_mulVec]
      refine (sum_le_sum fun _ _ => energyAdd ..).trans ?_
      rw [← Finset.mul_sum,sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (add_le_add ((h.2 _).2.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (raiseEnergy ..) hb)
          hp.le)) ?_) (by norm_num)
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        sum_le_sum (s := univ) fun i _ => raiseEnergy {i} (bracket T b *ᵥ x)
    refine (slotSplit T x d).trans ((sum_le_sum fun b _ => he b).trans ?_)
    rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,sliceCard,nsmul_eq_mul,
      ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ih' hp.le)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    have hc : (N.choose d:ℝ)*N ≤ 3*(N.choose (d+1):ℝ)*(d+1:ℝ) := by
      have hn' : N.choose d*N ≤ 3*N.choose (d+1)*(d+1) := by
        rw [mul_assoc 3,Nat.choose_succ_right_eq,← mul_assoc,mul_right_comm]
        nlinarith [Nat.mul_le_mul_left (N.choose d) (by omega : N ≤ 3*(N-d))]
      exact_mod_cast hn'
    rw [slotsCost]
    have hs := slotsNonneg d
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ 2*B*energy x)]

end Perm86.P1
