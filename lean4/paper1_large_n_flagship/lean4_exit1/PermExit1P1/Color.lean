module

public import PermExit1P1.RowModels

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N d : ℕ}

def survives (w : Fin d ↪ Fin N) (a : Fin N → Fin d) : ℝ :=
  if ∀ j, a (w j) = j then 1 else 0

theorem colorSurvival (w : Fin d ↪ Fin N) (hd : 0 < d) :
    (∑ a, survives w a) / Fintype.card (Fin N → Fin d) = ((d:ℝ)^d)⁻¹ := by
  let f (i : Fin N) (z : Fin d) : ℝ := if ∀ j, w j = i → z = j then 1 else 0
  have he (a : Fin N → Fin d) : survives w a = ∏ i, f i (a i) := by
    unfold survives
    split
    next h =>
      have h1 (i) : f i (a i) = 1 := ite_eq_left (fun j hj => hj ▸ h j)
      simp [h1]
    next h =>
      push Not at h
      obtain ⟨k,hk⟩ := h
      exact (prod_eq_zero (mem_univ (w k)) (ite_eq_right (fun hh => hk (hh k rfl)))).symm
  let S := univ.image w
  have hS : S.card = d := by simp [S,card_image_of_injective _ w.injective]
  have hh (i) : ∑ z, f i z = if i ∈ S then 1 else (d:ℝ) := by
    by_cases hi : i ∈ S
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      simp [S,f,w.injective.eq_iff]
    have h1 (j) : w j ≠ i := fun e => hi (mem_image.mpr ⟨j,mem_univ _,e⟩)
    simp [f,hi,h1]
  simp only [he,← Fintype.prod_sum f,hh]
  rw [prod_ite,prod_const,prod_const,one_pow,one_mul,
    show univ.filter (fun i => i ∉ S) = Sᶜ by ext; simp,card_compl,hS]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have hdn : d ≤ N := by simpa using Fintype.card_le_of_injective w w.injective
  have eq : (d:ℝ)^(N-d)*(d:ℝ)^d = (d:ℝ)^N := by rw [← pow_add,Nat.sub_add_cancel hdn]
  rw [← eq]
  field_simp

def recoveryCoeff (r : Letter) (b : Bool) : ℂ :=
  match r with
  | (false,false) => if b then 0 else 1
  | (true,false) => if b then -2*Complex.I else 2
  | (false,true) => if b then 2*Complex.I else 2
  | (true,true) => if b then 0 else 4

def recoveryBit (r : Letter) (b : Bool) (e : Triple) : ℝ :=
  match r with
  | (false,false) => 1
  | (true,true) => signR e.2.2
  | _ => if b then signR e.2.1 else signR e.1

theorem splitRecovery (r : Letter) (e : Triple) :
    recover r e = ∑ b, recoveryCoeff r b * (recoveryBit r b e:ℂ) ∧
    ∑ b, ‖recoveryCoeff r b‖ ≤ 4 := by
  rcases r with ⟨x,y⟩
  cases x <;> cases y <;>
    norm_num [recover,recoveryBit,recoveryCoeff,Fintype.sum_bool,norm_mul] <;> ring

theorem symbolExpansion (r : Fin d → Letter) (e : Fin d → Triple) :
    (∏ i, recover (r i) (e i)) =
      ∑ b : Fin d → Bool, (∏ i, recoveryCoeff (r i) (b i)) *
        ∏ i, (recoveryBit (r i) (b i) (e i):ℂ) := by
  simp only [(splitRecovery _ _).1]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

theorem symbolCost (r : Fin d → Letter) :
    ∑ b : Fin d → Bool, ‖∏ i, recoveryCoeff (r i) (b i)‖ ≤ (4:ℝ)^d := by
  simp only [norm_prod]
  rw [← Fintype.prod_sum (fun i b => ‖recoveryCoeff (r i) b‖)]
  simpa using prod_le_prod₀ (s := univ) (fun i _ => sum_nonneg fun _ _ => norm_nonneg _)
    (fun i _ => (splitRecovery (r i) (true,true,true)).2)

end Perm86.P1
