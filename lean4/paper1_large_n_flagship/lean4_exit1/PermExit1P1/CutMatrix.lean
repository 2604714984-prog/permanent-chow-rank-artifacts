module
public import PermExit1P1.SliceChaos

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j u v : ℕ} {c : ℝ}

def fits (D : ℕ) (F I : Board N) := Disjoint I F ∧ (I ∪ F).card = D

def rawQ (Q : LayerOp N D) (F I J : Board N) : ℂ := by
  classical
  exact if h : fits D F I ∧ fits D F J then
    Q ⟨I ∪ F,h.1.2⟩ ⟨J ∪ F,h.2.2⟩ else 0

def occupies (a : Bits N) (b : Bool) (I : Board N) := ∀ i ∈ I, a i = b

def cutQ (Q : LayerOp N D) (F : Board N) (a : Bits N) (u : ℕ) : LayerOp N u := by
  classical
  exact .of fun I J => if occupies a true I.val ∧ occupies a false J.val then
    rawQ Q F I.val J.val else 0

theorem cutContract (Q : LayerOp N D) (hq : contractive Q) (F : Board N) (a : Bits N) :
    contractive (cutQ Q F a u) := by
  classical
  let ok (b : Bool) (I : Slice N u) := fits D F I.val ∧ occupies a b I.val
  let E (b : Bool) : {I // ok b I} ↪ Slice N D :=
    ⟨fun I => ⟨I.val.val ∪ F,I.property.1.2⟩,by
      intro I J e
      have h : I.val.val ∪ F = J.val.val ∪ F := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext (by
        rw [← union_sdiff_cancel_right I.property.1.1,h,union_sdiff_cancel_right J.property.1.1]))⟩
  let M := Q.submatrix (E true) (E false)
  have hm : contractive M := by
    intro z
    have h : M *ᵥ z = (Q *ᵥ (coordinate (E false) *ᵥ z)) ∘ E true := by
      rw [mulVec_mulVec]
      ext i
      simp [M,mulVec,dotProduct,Matrix.mul_apply,coordinate]
    rw [h]
    exact (pullEnergy _ _).trans ((hq _).trans (pushEnergy _ _).le)
  let P (b) : {I // ok b I} ↪ Slice N u := Function.Embedding.subtype _
  have he : cutQ Q F a u = coordinate (P true) * M * (coordinate (P false))ᴴ := by
    ext I J
    rw [cutQ,of_apply,Matrix.mul_apply]
    by_cases hj : ok false J
    · rw [sum_eq_single (⟨J,hj⟩ : {J // ok false J})]
      · rw [Matrix.mul_apply]
        by_cases hi : ok true I
        · rw [sum_eq_single (⟨I,hi⟩ : {I // ok true I})]
          · simp [hi.2,hj.2,rawQ,hi.1,hj.1,coordinate,P,M,E]
            rfl
          · intro K _ hk
            have h : I ≠ K.val := fun e => hk (Subtype.ext e.symm)
            simp [coordinate,P,h]
          · simp
        have h (K : {I // ok true I}) : I ≠ K.val := fun e => hi (e.symm ▸ K.property)
        have z : (∑ K, coordinate (P true) I K * M K ⟨J,hj⟩) = 0 :=
          sum_eq_zero fun K _ => by simp [coordinate,P,h K]
        rw [z,zero_mul]
        unfold ok at hi
        unfold rawQ
        split_ifs <;> simp_all
      · intro K _ hk
        have h : J ≠ K.val := fun e => hk (Subtype.ext e.symm)
        simp [coordinate,P,h]
      · simp
    have h (K : {J // ok false J}) : J ≠ K.val := fun e => hj (e.symm ▸ K.property)
    have t : (∑ K, (coordinate (P true) * M) I K * (coordinate (P false))ᴴ K J) = 0 :=
      sum_eq_zero fun K _ => by simp [P,coordinate,h]
    rw [t]
    unfold ok at hj
    unfold rawQ
    split_ifs <;> simp_all
  rw [he]
  exact padContract _ _ _ hm

def crossQ (Q : LayerOp N D) (F : Board N) (u : ℕ) : LayerOp N u :=
  .of fun I J => if Disjoint I.val J.val then rawQ Q F I.val J.val else 0

def cutWeight (N u : ℕ) : ℝ := 2^(u+u) / Fintype.card (Bits N)

theorem cutAverage (Q : LayerOp N D) (F : Board N) (u : ℕ) :
    crossQ Q F u = (cutWeight N u:ℂ) • ∑ a, cutQ Q F a u := by
  classical
  ext I J
  rw [crossQ,of_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  by_cases h : Disjoint I.val J.val
  · let f (i : Fin N) (b : Bool) : ℂ :=
      if (i ∈ I.val → b = true) ∧ (i ∈ J.val → b = false) then 1 else 0
    have ht (a : Bits N) : cutQ Q F a u I J = (∏ i, f i (a i))*rawQ Q F I.val J.val := by
      rw [cutQ,of_apply]
      split
      next ha =>
        rw [prod_eq_one (fun i _ => ite_eq_left (And.intro (ha.1 i) (ha.2 i))),one_mul]
      next ha =>
        obtain ⟨i,hi⟩ : ∃ i, ¬ ((i ∈ I.val → a i = true) ∧ (i ∈ J.val → a i = false)) := by
          by_contra! t
          exact ha ⟨fun i => (t i).1,fun i => (t i).2⟩
        rw [prod_eq_zero (mem_univ i) (ite_eq_right hi),zero_mul]
    have hf (i) : (∑ b, f i b) = if i ∈ I.val ∪ J.val then 1 else 2 := by
      by_cases hi : i ∈ I.val
      · simp [f,hi,disjoint_left.mp h hi]
      by_cases hj : i ∈ J.val <;> norm_num [f,Fintype.sum_bool,hi,hj]
    simp only [ht,← Finset.sum_mul,← Fintype.prod_sum f,hf,ite_eq_left h]
    rw [prod_ite,prod_const,prod_const,one_pow,one_mul,
      show univ.filter (fun i => i ∉ I.val ∪ J.val) = (I.val ∪ J.val)ᶜ by ext; simp,
      card_compl,card_union_of_disjoint h,I.property,J.property,← mul_assoc]
    have hn : u+u ≤ N := by
      simpa [card_union_of_disjoint h,I.property,J.property] using card_le_univ (I.val ∪ J.val)
    simp only [cutWeight,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_ofNat,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
    rw [div_mul_eq_mul_div,← pow_add,Nat.add_sub_of_le hn,div_self (by positivity),one_mul]
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp h
  have h0 (a) : ¬(occupies a true I.val ∧ occupies a false J.val) := fun t =>
    (by decide : true ≠ false) ((t.1 i hi).symm.trans (t.2 i hj))
  simp [cutQ,h0,not_disjoint_iff.mpr ⟨i,hi,hj⟩]

theorem crossNorm (Q : LayerOp N D) (hq : contractive Q) (F : Board N) :
    ‖crossQ Q F u‖ ≤ (2:ℝ)^(u+u) := by
  have hn : (0:ℝ) < Fintype.card (Bits N) := by exact_mod_cast Fintype.card_pos
  rw [cutAverage,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (by unfold cutWeight; positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum fun a _ =>
    (opContract _).mp (cutContract Q hq F a))) (by unfold cutWeight;positivity)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,cutWeight,div_mul_cancel₀ _ hn.ne']

end Perm86.P1
