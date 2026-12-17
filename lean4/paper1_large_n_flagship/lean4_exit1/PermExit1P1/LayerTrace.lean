module

public import PermExit1P1.Operators

@[expose] public section

open Finset Matrix Module
noncomputable section
namespace Perm86.P1


variable {N D j q : ℕ} {c : ℝ}

def layerSum (N q : ℕ) : Op N →ₗ[ℂ] ℂ where
  toFun M := ∑ X : Slice N q, M X.val X.val
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [mul_sum]

def layerTrace (q : ℕ) (M : Op N) := layerSum N q M / N.choose q

theorem forwardDiagonal (a b X : Board N) :
    (raiseSet a * (raiseSet b)ᴴ) X X =
      if a = b then (if a ⊆ X then 1 else 0) else 0 := by
  rw [forwardEntry]
  have e : a ⊆ X ∧ b ⊆ X ∧ X \ a = X \ b ↔ a = b ∧ a ⊆ X := by
    constructor
    · rintro ⟨ha,hb,h⟩
      refine ⟨?_,ha⟩
      ext i
      have hi := Finset.ext_iff.mp h i
      simp only [mem_sdiff] at hi
      exact ⟨fun x => by have := ha x; tauto,fun x => by have := hb x; tauto⟩
    · rintro ⟨rfl,h⟩
      exact ⟨h,h,rfl⟩
  simp only [e,ite_and]

theorem backwardDiagonal (a b X : Board N) :
    ((raiseSet b)ᴴ * raiseSet a) X X =
      if a = b then (if X ⊆ aᶜ then 1 else 0) else 0 := by
  rw [backwardEntry]
  have e : Disjoint b X ∧ Disjoint a X ∧ b ∪ X = a ∪ X ↔ a = b ∧ X ⊆ aᶜ := by
    rw [subset_compl_iff_disjoint_right, disjoint_comm (a := X)]
    constructor
    · rintro ⟨hb,ha,h⟩
      refine ⟨?_,ha⟩
      ext i
      have hi := Finset.ext_iff.mp h i
      simp only [mem_union] at hi
      exact ⟨fun x => by have := disjoint_left.mp ha x; tauto,
        fun x => by have := disjoint_left.mp hb x; tauto⟩
    · rintro ⟨rfl,h⟩
      exact ⟨h,h,rfl⟩
  simp only [e,ite_and]

theorem forwardSum (hq : q ≤ N) (a b : Slice N D) :
    layerSum N q (raiseSet a.val * (raiseSet b.val)ᴴ) =
      if a = b then ((N-D).choose (N-q):ℂ) else 0 := by
  change (∑ X : Slice N q, _ ) = _
  simp_rw [forwardDiagonal, Subtype.val_inj]
  split_ifs with h
  · have e := congrArg Complex.ofReal (overCount a.val q hq)
    rw [a.property] at e
    simpa [h] using e
  · simp

theorem backwardSum (q : ℕ) (a b : Slice N D) :
    layerSum N q ((raiseSet b.val)ᴴ * raiseSet a.val) =
      if a = b then ((N-D).choose q:ℂ) else 0 := by
  change (∑ X : Slice N q, _ ) = _
  simp_rw [backwardDiagonal, Subtype.val_inj]
  split_ifs with h
  · have e := congrArg Complex.ofReal (underCount a.valᶜ q)
    rw [card_compl, Fintype.card_fin,a.property] at e
    simpa [h] using e
  · simp

theorem binomialTransfer (hq : q ≤ N) :
    ((N-D).choose (N-q):ℂ) * N.choose D = N.choose q * (q.choose D:ℂ) := by
  by_cases hd : D ≤ q
  · rw [← Nat.choose_symm (show N-q ≤ N-D by omega),show N-D-(N-q) = q-D by omega,
      mul_comm]
    exact_mod_cast (Nat.choose_mul (n := N) hd).symm
  · by_cases h : D ≤ N
    · rw [Nat.choose_eq_zero_of_lt (by omega : N-D < N-q),
        Nat.choose_eq_zero_of_lt (by omega : q < D)]
      simp
    · simp [Nat.choose_eq_zero_of_lt (show N < D by omega),
        Nat.choose_eq_zero_of_lt (show q < D by omega)]

namespace SpectralData

variable (S : SpectralData N D j c)

theorem traceT (hq : q ≤ N) :
    layerTrace q S.T = (S.total:ℂ)*q.choose D / ((S.plus:ℂ)*N.choose D) := by
  rw [layerTrace,expandT,map_smul]
  simp only [map_sum,map_smul,forwardSum hq,smul_eq_mul,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,↓reduceIte,← sum_mul]
  have he : ∑ a, S.Q a a = (S.total:ℂ) := S.trQ
  rw [he]
  have hd : (N.choose D:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos S.degree.2).ne'
  have hq' : (N.choose q:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hq).ne'
  have hp : (S.plus:ℂ) ≠ 0 := by exact_mod_cast S.positiveConstants.2.1.ne'
  field_simp
  linear_combination S.total * binomialTransfer (D := D) hq

theorem traceU (hq : q ≤ N) :
    layerTrace q S.U = (S.total:ℂ)*(N-q).choose D / ((S.minus:ℂ)*N.choose D) := by
  rw [layerTrace,expandU,map_smul]
  simp only [map_sum,map_smul,backwardSum,smul_eq_mul,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,↓reduceIte,← sum_mul]
  have he : ∑ a, S.Q a a = (S.total:ℂ) := S.trQ
  rw [he]
  have hd : (N.choose D:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos S.degree.2).ne'
  have hq' : (N.choose q:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hq).ne'
  have hp : (S.minus:ℂ) ≠ 0 := by exact_mod_cast S.positiveConstants.2.2.ne'
  have e := binomialTransfer (D := D) (Nat.sub_le N q)
  rw [Nat.sub_sub_self hq, Nat.choose_symm hq] at e
  field_simp
  linear_combination S.total * e

end SpectralData
end Perm86.P1
