module
public import PermExit1P1.TypeBound

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D u v k : ℕ}

def matchWord (A B C R I J : Board N) :=
  R ⊆ A ∩ B ∧ C = (A ∩ B) \ R ∧ I = A \ B ∧ J = B \ A

theorem matchIff (A B C R I J : Board N) :
    matchWord A B C R I J ↔
    Disjoint C R ∧ Disjoint I J ∧ Disjoint I (C ∪ R) ∧ Disjoint J (C ∪ R) ∧
      A = I ∪ (C ∪ R) ∧ B = J ∪ (C ∪ R) := by
  simp only [matchWord,disjoint_left,Finset.subset_iff,Finset.ext_iff,mem_sdiff,
    mem_inter,mem_union,← forall_and]
  exact forall_congr' fun i => by grind

theorem blockEntry (Q : LayerOp N D) (C : Board N) (R : Slice N v) (I J : Slice N u) :
    blockMatrix Q C u v R I J = ∑ A, ∑ B,
      if R.val ⊆ A.val ∩ B.val ∧ C = (A.val ∩ B.val) \ R.val ∧
        I.val = A.val \ B.val ∧ J.val = B.val \ A.val then Q A B else 0 := by
  classical
  let F := C ∪ R.val
  have he (A B : Slice N D) :
      (R.val ⊆ A.val ∩ B.val ∧ C = (A.val ∩ B.val) \ R.val ∧
        I.val = A.val \ B.val ∧ J.val = B.val \ A.val) ↔
      Disjoint C R.val ∧ Disjoint I.val J.val ∧ (fits D F I.val ∧ fits D F J.val) ∧
        A.val = I.val ∪ F ∧ B.val = J.val ∪ F := by
    rw [← matchWord,matchIff]
    unfold fits F
    constructor
    · rintro ⟨h1,h2,h3,h4,h5,h6⟩
      exact ⟨h1,h2,⟨⟨h3,h5 ▸ A.property⟩,⟨h4,h6 ▸ B.property⟩⟩,h5,h6⟩
    rintro ⟨h1,h2,⟨h3,h4⟩,h5,h6⟩
    exact ⟨h1,h2,h3.1,h4.1,h5,h6⟩
  simp only [he,blockMatrix]
  by_cases h : Disjoint C R.val ∧ Disjoint I.val J.val ∧ fits D F I.val ∧ fits D F J.val
  · let A : Slice N D := ⟨I.val ∪ F,h.2.2.1.2⟩
    let B : Slice N D := ⟨J.val ∪ F,h.2.2.2.2⟩
    have e1 (X : Slice N D) : X.val = I.val ∪ F ↔ X = A := ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
    have e2 (X : Slice N D) : X.val = J.val ∪ F ↔ X = B := ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
    simp only [h.1,h.2.1,h.2.2,e1,e2,true_and,ite_and,↓reduceIte,crossQ,of_apply,
      rawQ,show C ∪ R.val = F from rfl]
    simp [A,B]
  have ht (A B : Slice N D) : ¬(Disjoint C R.val ∧ Disjoint I.val J.val ∧
      (fits D F I.val ∧ fits D F J.val) ∧ A.val = I.val ∪ F ∧ B.val = J.val ∪ F) :=
    fun t => h ⟨t.1,t.2.1,t.2.2.1⟩
  simp only [ht,↓reduceIte,sum_const_zero]
  unfold F at h
  split
  · rw [crossQ,of_apply]
    unfold rawQ
    split_ifs <;> tauto
  rfl

theorem uniqueSlice (X : Board N) (a : ℂ) :
    (∑ I : Slice N k, if I.val = X then a else 0) = if X.card = k then a else 0 := by
  split
  next h =>
    have he (I : Slice N k) : I.val = X ↔ I = ⟨X,h⟩ := ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
    simp [he]
  next h =>
    exact sum_eq_zero fun I _ => ite_eq_right fun (e : I.val = X) => h ((congrArg card e.symm).trans I.property)

set_option maxHeartbeats 600000 in
theorem typeByPair (Q : LayerOp N D) (u v : ℕ) (e : Signs N) :
    typeForm Q u v e = ∑ A : Slice N D, ∑ B : Slice N D,
      ∑ R : Slice N v, if R.val ⊆ A.val ∩ B.val ∧ (A.val \ B.val).card = u then
        Q A B * wordValue (A.val \ B.val) (B.val \ A.val) R.val e else 0 := by
  unfold typeForm wordSum
  simp only [blockEntry,Finset.sum_mul]
  let P := Slice N (D-(u+v)) × Slice N v × Slice N u × Slice N u
  let T := Slice N D × Slice N D
  let f (x : P) (y : T) : ℂ :=
    (if x.2.1.val ⊆ y.1.val ∩ y.2.val ∧ x.1.val = (y.1.val ∩ y.2.val) \ x.2.1.val ∧
      x.2.2.1.val = y.1.val \ y.2.val ∧ x.2.2.2.val = y.2.val \ y.1.val then Q y.1 y.2 else 0) *
        wordValue x.2.2.1.val x.2.2.2.val x.2.1.val e
  have aux : (∑ x : P, ∑ y : T, f x y) = ∑ y : T, ∑ x : P, f x y := sum_comm
  unfold P T at aux
  simp only [Fintype.sum_prod_type] at aux
  rw [show (∑ C, ∑ R, ∑ I, ∑ J, ∑ A, ∑ B, f (C,R,I,J) (A,B)) = _ from aux]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun R _ => ?_
  have ha := card_sdiff_add_card_inter A.val B.val
  have hb := card_sdiff_add_card_inter B.val A.val
  rw [inter_comm] at hb
  rw [A.property] at ha
  rw [B.property] at hb
  by_cases hr : R.val ⊆ A.val ∩ B.val
  · have hc := card_sdiff_of_subset hr
    rw [R.property] at hc
    have he (C : Slice N (D-(u+v))) (I J : Slice N u) :
        f (C,R,I,J) (A,B) =
        if J.val = B.val \ A.val then if I.val = A.val \ B.val then
          if C.val = (A.val ∩ B.val) \ R.val then
            Q A B * wordValue (A.val \ B.val) (B.val \ A.val) R.val e else 0 else 0 else 0 := by
      unfold f
      dsimp only
      by_cases hj : J.val = B.val \ A.val
      · by_cases hi : I.val = A.val \ B.val
        · simp [hr,hi,hj,ite_mul]
        simp [hi]
      simp [hj]
    change (∑ C, ∑ I, ∑ J, f (C,R,I,J) (A,B)) = _
    simp only [he,uniqueSlice,hr,true_and]
    by_cases h : (A.val \ B.val).card = u
    · simp only [show (B.val \ A.val).card = u by omega,h,↓reduceIte,uniqueSlice,
        show ((A.val ∩ B.val) \ R.val).card = D-(u+v) by omega]
    simp [show (B.val \ A.val).card ≠ u by omega,h]
  simp only [f,hr,false_and,↓reduceIte,zero_mul,sum_const_zero]

end Perm86.P1
