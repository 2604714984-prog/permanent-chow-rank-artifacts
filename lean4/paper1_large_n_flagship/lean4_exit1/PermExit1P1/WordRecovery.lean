module
public import PermExit1P1.TypeForm

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N q : ℕ}

def wordCode (I J R : Board N) (i : Fin N) : Letter :=
  if i ∈ R then (true,true) else if i ∈ I then (true,false) else
    if i ∈ J then (false,true) else (false,false)

theorem prodSupport (I : Board N) (f : Fin N → ℂ) :
    (∏ i, if i ∈ I then f i else 1) = ∏ i ∈ I, f i := by
  rw [← prod_filter,show univ.filter (fun i => i ∈ I) = I by ext; simp]

theorem wordRecover (A B R : Board N) (h : R ⊆ A ∩ B) (p : ℝ) :
    representation (effect p) (wordValue (A \ B) (B \ A) R) =
      centeredWord A B R (p:ℂ) := by
  let I := A \ B
  let J := B \ A
  have d (i) : ¬(i ∈ I ∧ i ∈ J) ∧ ¬(i ∈ R ∧ i ∈ I) ∧ ¬(i ∈ R ∧ i ∈ J) := by
    have hr : i ∈ R → i ∈ A ∩ B := fun hi => h hi
    simp only [I,J,mem_sdiff,mem_inter] at *
    tauto
  have he : wordValue I J R = fun e => ∏ i, recover (wordCode I J R i) (e i) := by
    funext e
    rw [wordValue,letters,letters,letters,← prodSupport R,← prodSupport I,← prodSupport J,
      ← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have := d i
    unfold wordCode
    split_ifs <;> first | (solve | simp [recover]) | tauto
  rw [he,recoverDistinct]
  ext X Y
  let ok (i : Fin N) := (i ∈ I → i ∈ X) ∧ (i ∈ J → i ∈ Y) ∧
      (i ∈ X ∧ i ∉ I ↔ i ∈ Y ∧ i ∉ J)
  classical
  have hf (i) : letterOp p (wordCode I J R i) (bit X i) (bit Y i) =
      (if ok i then (1:ℂ) else 0) * (if i ∈ R then occ X i - p else 1) := by
    have := d i
    by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> by_cases hr : i ∈ R <;>
      try tauto
    all_goals by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;>
      simp [wordCode,ok,hi,hj,hr,hx,hy,letterOp,bit,occ]
  rw [letterTensor,of_apply,centeredWord,of_apply,exchange,forwardEntry]
  simp only [hf,prod_mul_distrib,prodSupport]
  have eq : I ⊆ X ∧ J ⊆ Y ∧ X \ I = Y \ J ↔ ∀ i, ok i := by
    simp only [Finset.subset_iff,Finset.ext_iff,mem_sdiff,← forall_and,ok]
  change _ = (if I ⊆ X ∧ J ⊆ Y ∧ X \ I = Y \ J then (1:ℂ) else 0) * _
  simp only [eq]
  split
  next t => simp [t]
  next t =>
    obtain ⟨i,hi⟩ := not_forall.mp t
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi)]

def frameMap (N q : ℕ) : (Signs N → ℂ) →ₗ[ℂ] LayerOp N q where
  toFun f := representation (restrictFrame q ((q:ℝ)/N)) f
  map_add' := by intros; simp [representation,add_smul,sum_add_distrib]
  map_smul' := by intros; simp [representation,Finset.smul_sum,smul_smul]

theorem frameWord (A B R : Board N) (h : R ⊆ A ∩ B) :
    frameMap N q (wordValue (A \ B) (B \ A) R) =
      onLayer q (centeredWord A B R ((q:ℂ)/N)) := by
  have he := wordRecover A B R h ((q:ℝ)/N)
  rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast] at he
  rw [← he]
  ext X Y
  simp [frameMap,representation,onLayer,restrictFrame,Matrix.sum_apply,Matrix.smul_apply]

theorem frameOne (z : ℂ) : frameMap N q (fun _ => z) = z • 1 := by
  change (∑ e, z • restrictFrame q ((q:ℝ)/N) (N := N) e) = _
  rw [← Finset.smul_sum,restrictedMean]

end Perm86.P1
