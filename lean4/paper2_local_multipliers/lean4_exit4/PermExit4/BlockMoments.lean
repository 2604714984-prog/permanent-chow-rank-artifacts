module
public import PermExit4.RepeatedPool
public import PermExit4.BooleanComplex

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {J K : Type*} [Field K] [Fintype J] [DecidableEq J]
  {B C S : Finset J} {d k : ℕ}
variable {A : Type*} {s : Finset A} {b : A → Finset J} {c : A → K}
  {x : Words J K}
variable [DecidableEq A] [Fintype A]

variable [CharZero K]

def moment (c : K) (M k : ℕ) := falling c k / falling (M : K) k

theorem moment_step (c : K) {M : ℕ} (hk : k < M) :
    ((M : K)-k) * moment c M (k+1) = (c-k) * moment c M k := by
  have h : (M : K)-k ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hk.ne')
  simp only [moment,falling,prod_range_succ]
  rw [div_mul_eq_div_div, mul_div_cancel₀ _ h, ← mul_div_assoc, mul_comm]

def blockMass (b : A → Finset J) (c : A → K) (S : Finset J) :=
  ∏ i, moment (c i) (b i).card (b i ∩ S).card

def productFunctional (b : A → Finset J) (c : A → K) : Words J K →ₗ[K] K :=
  extendWords (blockMass b c)

omit [DecidableEq A] [CharZero K] in
theorem mass_one : productFunctional b c (z K ∅) = 1 := by
  simp [productFunctional,blockMass,moment,falling]

omit [Fintype J] in
theorem new_label (hp : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (a : A) (hS : S.card < (b a).card)
    (j : J) (hj : j ∈ b a) (hn : j ∉ S) :
    (((b a).card : K)-(b a ∩ S).card) * blockMass b c (insert j S) =
      (c a - (b a ∩ S).card) * blockMass b c S := by
  let v := fun (T : Finset J) i => moment (c i) (b i).card (b i ∩ T).card
  have he : b a ∩ insert j S = insert j (b a ∩ S) := by
    ext k; by_cases h : k = j <;> simp [h,hj]
  have e : ∏ i ∈ univ.erase a, v (insert j S) i = ∏ i ∈ univ.erase a, v S i := by
    refine prod_congr rfl fun i hi => ?_
    have hh := Finset.disjoint_right.mp (hp i a (mem_erase.mp hi).1) hj
    have ht : b i ∩ insert j S = b i ∩ S := by ext k; by_cases h : k = j <;> simp [h,hh]
    simp [v,ht]
  change _ * ∏ i, v (insert j S) i = _ * ∏ i, v S i
  rw [← mul_prod_erase _ _ (mem_univ a),← mul_prod_erase univ (v S) (mem_univ a),e,
    ← mul_assoc,← mul_assoc]
  congr 1
  simp only [v,he,card_insert_of_notMem (show j ∉ b a ∩ S from fun h => hn (mem_inter.mp h).2)]
  exact moment_step _ ((card_le_card inter_subset_right).trans_lt hS)

theorem block_moments (hp : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (a : A) (hS : S.card < (b a).card) :
    productFunctional b c (block (b a) (c a) (z K S)) = 0 := by
  let r := (b a ∩ S).card
  have hr : r < (b a).card := (card_le_card inter_subset_right).trans_lt hS
  let t := b a \ (b a ∩ S)
  let d := ((b a).card : K)-r
  have hd : d ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hr.ne')
  have he : (t.card : K) = d := by
    rw [show t.card = (b a).card-r from card_sdiff_of_subset inter_subset_left,
      Nat.cast_sub hr.le]
  simp only [block, LinearMap.sub_apply, LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.id_apply,productFunctional,map_sub,map_sum,map_smul,pick_z,extend_z,smul_eq_mul]
  rw [← sum_sdiff (show b a ∩ S ⊆ b a from inter_subset_left)]
  have h1 : ∑ j ∈ b a ∩ S, blockMass b c (insert j S) = (r : K)*blockMass b c S := by
    rw [sum_congr (s₂ := b a ∩ S) rfl (fun j hj =>
      congrArg (blockMass b c) (insert_eq_of_mem (mem_inter.mp hj).2)),sum_const,nsmul_eq_mul]
  have h2 : ∑ j ∈ t, blockMass b c (insert j S) = (c a-r)*blockMass b c S := by
    apply mul_left_cancel₀ hd
    rw [mul_sum]
    have eq (j) (hj : j ∈ t) := new_label (c := c) hp a hS j (mem_sdiff.mp hj).1
      (fun h => (mem_sdiff.mp hj).2 (mem_inter.mpr ⟨(mem_sdiff.mp hj).1,h⟩))
    rw [sum_congr (s₂ := t) rfl eq,sum_const,nsmul_eq_mul,he]
  rw [h1,h2]
  ring

end PermExit4

