module

public import PermExit1P1.Commutation

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


variable {N d : ℕ}

def reverseBlock (M : LayerOp N d) : Op N :=
  ∑ b : Slice N d, ∑ a : Slice N d, M b a • ((raiseSet b.val)ᴴ * raiseSet a.val)

def comm (T : Op N) (i : Fin N) := T * raiseSet {i} - raiseSet {i} * T

def stack (M : LayerOp N d) (x : Board N → ℂ) (b : Slice N d) :=
  ∑ a : Slice N d, M b a • (raiseSet a.val *ᵥ x)

theorem stackIdentity (M : LayerOp N d) (x : Board N → ℂ) (i : Fin N) :
    comm (reverseBlock M) i *ᵥ x =
      ∑ b ∈ univ.filter (fun b : Slice N d => i ∈ b.val),
        reflectAt i *ᵥ ((raiseSet (b.val.erase i))ᴴ *ᵥ stack M x b) := by
  simp only [comm,reverseBlock,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,← sum_sub_distrib,← smul_sub,commutatorWord,sum_mulVec,smul_mulVec]
  rw [sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : i ∈ b.val
  · simp only [hb,↓reduceIte,stack,Matrix.mulVec_sum,mulVec_smul,mulVec_mulVec,Matrix.mul_assoc]
  · simp [hb]

theorem energySum {I : Type} (s : Finset I) (y : I → Board N → ℂ) :
    energy (∑ i ∈ s, y i) ≤ s.card * ∑ i ∈ s, energy (y i) := by
  unfold energy
  rw [sum_comm (s := s),Finset.mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [Finset.sum_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖y i X‖)

theorem stackEnergy (M : LayerOp N d) (x : Board N → ℂ) {K : ℝ}
    (hk : 0 ≤ K) (hm : ∀ z, energy (M *ᵥ z) ≤ K * energy z) :
    ∑ b, energy (stack M x b) ≤ K * N.choose d * energy x := by
  let z (X) (a : Slice N d) := (raiseSet a.val *ᵥ x) X
  have e (X b) : stack M x b X = (M *ᵥ z X) b := by
    simp only [stack,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,z]
  calc
    _ = ∑ X, energy (M *ᵥ z X) := by
      simp only [energy,e]
      rw [sum_comm]
    _ ≤ ∑ X, K * energy (z X) := sum_le_sum fun X _ => hm _
    _ = K * ∑ a : Slice N d, energy (raiseSet a.val *ᵥ x) := by
      unfold energy z
      rw [← Finset.mul_sum,sum_comm]
    _ ≤ K * ∑ _a : Slice N d, energy x :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => raiseEnergy ..) hk
    _ = _ := by rw [sum_const,card_univ,sliceCard,nsmul_eq_mul,mul_assoc]

theorem stackedCommutator (hd : d ≤ N) (M : LayerOp N d) (x : Board N → ℂ) {K : ℝ}
    (hk : 0 ≤ K) (hm : ∀ z, energy (M *ᵥ z) ≤ K * energy z) :
    ∑ i, energy (comm (reverseBlock M) i *ᵥ x) ≤
      ((N-1).choose (N-d):ℝ)*d*(K*N.choose d*energy x) := by
  let y := stack M x
  have e (i : Fin N) :
      ((univ.filter (fun b : Slice N d => i ∈ b.val)).card:ℝ) =
        (N-1).choose (N-d) := by
    simpa only [singleton_subset_iff,card_singleton,sum_boole] using
      overCount ({i} : Board N) d hd
  calc
    _ ≤ ∑ i : Fin N, ((N-1).choose (N-d):ℝ) *
        ∑ b ∈ univ.filter (fun b : Slice N d => i ∈ b.val), energy (y b) := by
      refine sum_le_sum fun i _ => ?_
      rw [stackIdentity,← e i]
      refine (energySum _ _).trans (mul_le_mul_of_nonneg_left
        (sum_le_sum fun b _ => ?_) (by positivity))
      rw [reflectEnergy]
      exact deleteEnergy ..
    _ = ((N-1).choose (N-d):ℝ)*d*∑ b, energy (y b) := by
      simp only [sum_filter]
      rw [← Finset.mul_sum,sum_comm,mul_assoc,Finset.mul_sum (a := (d:ℝ))]
      congr 1
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_filter,show univ.filter (fun i => i ∈ b.val) = b.val by ext; simp,
        sum_const,nsmul_eq_mul,b.property]
    _ ≤ _ := mul_le_mul_of_nonneg_left (stackEnergy M x hk hm) (by positivity)

theorem reversedCommutator (hd : d ≤ N) (M : LayerOp N d) (hm : contractive M)
    (x : Board N → ℂ) :
    ∑ i, energy (comm (reverseBlock (reversal M)) i *ᵥ x) ≤
      ((N-1).choose (N-d):ℝ)*d*(((3:ℝ)^d)^2*N.choose d*energy x) :=
  stackedCommutator hd _ x (by positivity) (reverseSchur M hm)

end Perm86.P1
