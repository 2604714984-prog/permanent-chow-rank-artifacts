module
public import PermExit4.Words

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {J K : Type*} [Field K] [Fintype J] [DecidableEq J]
  {B C S : Finset J} {d k : ℕ}

theorem inc_dec_ne {i j : J} (h : i ≠ j) (x : Words J K) :
    decOp i (inc j x) = inc j (decOp i x) := by
  induction x using word_induction with
  | word S _ =>
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [inc, decOp, hi, hj, h, h.symm, erase_insert_of_ne h.symm]
  | _ => simp_all

theorem ladder_word (B S : Finset J) :
    down B (up B (z K S)) - up B (down B (z K S)) =
    ((B.card : K) - 2 * (B ∩ S).card) • z K S := by
  simp only [up, down, LinearMap.sum_apply, map_sum]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i ∈ B, ((1 : K) - 2 * (if i ∈ S then 1 else 0)) • z K S := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_sub_distrib, sum_eq_single_of_mem i hi]
      · by_cases h : i ∈ S
        · simp [inc, decOp, h, insert_erase h, show (1 : K) - 2 = -1 by ring]
        · simp [inc, decOp, h]
      · intro j _ hn
        rw [inc_dec_ne hn, sub_self]
    _ = _ := by
      rw [← sum_smul, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul,
        mul_one, show B.filter (· ∈ S) = B ∩ S by ext; simp]

theorem ladder (B : Finset J) (k : ℕ) (x : Words J K) :
    down B (up B (level B k x)) = up B (down B (level B k x)) +
      ((B.card : K) - 2 * k) • level B k x := by
  induction x using word_induction with
  | zero => simp
  | word S _ =>
    rw [level_z]
    split
    · rename_i h
      rw [← h]
      exact (sub_eq_iff_eq_add'.mp (ladder_word B S))
    · simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]; abel
  | smul r a ha => simp only [map_smul, ha, smul_add]; module

theorem down_level (B : Finset J) (k : ℕ) (x : Words J K) :
    level B k (down B x) = down B (level B (k+1) x) := by
  simp only [down, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun j hj => ?_
  induction x using word_induction with
  | word S _ =>
    by_cases h : j ∈ S
    · have eq : B ∩ S.erase j = (B ∩ S).erase j := by ext; simp; tauto
      have hj' := mem_inter.mpr ⟨hj,h⟩
      have hp := Finset.card_pos.mpr ⟨j,hj'⟩
      simp [decOp, h, eq, card_erase_of_mem hj',
        show (B ∩ S).card - 1 = k ↔ (B ∩ S).card = k+1 by omega, apply_ite]
      split <;> simp_all
    · simp [decOp, h, apply_ite]
  | _ => simp_all

theorem down_zero (B : Finset J) (x : Words J K) : down B (level B 0 x) = 0 := by
  rw [down, LinearMap.sum_apply]
  refine sum_eq_zero fun j hj => ?_
  induction x using word_induction with
  | word S _ =>
    by_cases h : j ∈ S
    · have hp := Finset.card_pos.mpr ⟨j,mem_inter.mpr ⟨hj,h⟩⟩
      rw [level_z, ite_eq_right hp.ne', map_zero]
    · simp [decOp, h, apply_ite]
  | _ => simp_all

theorem block_word (B : Finset J) (c : K) (S : Finset J) :
    block B c (z K S) = up B (z K S) + (((B ∩ S).card : K) - c) • z K S := by
  simp only [block, up, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_smul, ← add_sub_assoc]
  congr 1
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ B, (if i ∈ S then (1 : K) else 0) • z K S := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ S <;> simp [inc, h]
    _ = _ := by rw [← sum_smul, sum_boole, show B.filter (· ∈ S) = B ∩ S by ext; simp]

theorem block_level (B : Finset J) (c : K) (k : ℕ) (x : Words J K) :
    block B c (level B k x) = up B (level B k x) + ((k : K) - c) • level B k x := by
  induction x using word_induction with
  | word S _ =>
    rw [level_z]
    split
    · rename_i h
      rw [← h, block_word]
    · simp
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]; abel
  | smul r a ha => simp only [map_smul, ha, smul_add]; module

theorem level_up (B : Finset J) (k : ℕ) (x : Words J K) :
    level B (k+1) (up B x) = up B (level B k x) := by
  simp only [up, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun j hj => ?_
  induction x using word_induction with
  | word S _ =>
    by_cases h : j ∈ S
    · simp [inc, h, apply_ite]
    · have eq : B ∩ insert j S = insert j (B ∩ S) := by ext i; by_cases e : i = j <;> simp [e,hj]
      simp [inc, h, apply_ite, eq]
      split <;> simp_all
  | _ => simp_all

theorem level_block (B : Finset J) (c : K) (k : ℕ) (x : Words J K) :
    level B (k+1) (block B c x) = up B (level B k x) +
      (((k+1 : ℕ) : K) - c) • level B (k+1) x := by
  rw [← level_up]
  induction x using word_induction with
  | word S _ =>
    rw [block_word, map_add, map_smul, level_z]
    split <;> simp_all
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]; abel
  | smul r a ha => simp only [map_smul, ha, smul_add]; module


theorem comm_block {L : Module.End K (Words J K)} (c : K)
    (h : ∀ j ∈ C, ∀ x, L (pick j x) = pick j (L x)) (x : Words J K) :
    L (block C c x) = block C c (L x) := by
  simp only [block, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_sub, map_smul, map_sum]
  rw [sum_congr (s₂ := C) rfl (fun j hj => h j hj x)]

theorem level_comm (h : Disjoint B C) (c : K) (k : ℕ) (x : Words J K) :
    level B k (block C c x) = block C c (level B k x) := by
  refine comm_block c (fun j hj y => ?_) x
  have hn := Finset.disjoint_right.mp h hj
  induction y using word_induction with
  | word S _ =>
    have eq : B ∩ insert j S = B ∩ S := by ext i; by_cases e : i = j <;> simp [e, hn]
    rw [pick_z, level_z, level_z, eq]
    split <;> simp
  | _ => simp_all

theorem down_comm (h : Disjoint B C) (c : K) (x : Words J K) :
    down B (block C c x) = block C c (down B x) := by
  refine comm_block c (fun j hj y => ?_) x
  simp only [down, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun i hi => ?_
  have hn : i ≠ j := fun e => Finset.disjoint_left.mp h hi (e.symm ▸ hj)
  induction y using word_induction with
  | word S _ => by_cases he : i ∈ S <;> simp [decOp, he, hn, erase_insert_of_ne hn.symm]
  | _ => simp_all

theorem up_comm (h : Disjoint B C) (c : K) (x : Words J K) :
    up B (block C c x) = block C c (up B x) := by
  refine comm_block c (fun j hj y => ?_) x
  simp only [up, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun i hi => ?_
  have hn : i ≠ j := fun e => Finset.disjoint_left.mp h hi (e.symm ▸ hj)
  induction y using word_induction with
  | word S _ => by_cases he : i ∈ S <;> simp [inc, he, hn, insert_comm i j]
  | _ => simp_all

theorem level_idem (B : Finset J) (k : ℕ) (x : Words J K) :
    level B k (level B k x) = level B k x := by
  funext S
  simp [level_apply]
  tauto

theorem level_low (B : Finset J) (k : ℕ) {x : Words J K} (hx : x ∈ low J K d) :
    level B k x ∈ low J K d := by
  intro S h
  simp [level_apply, hx S h]

end PermExit4

