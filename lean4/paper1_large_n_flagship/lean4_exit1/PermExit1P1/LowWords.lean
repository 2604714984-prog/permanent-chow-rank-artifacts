module
public import PermExit1P1.Expansion

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j q : ℕ} {c : ℝ}

def oneSite (N : ℕ) : Fin N ≃ Slice N 1 :=
  Equiv.ofBijective (fun i => (⟨{i},by simp⟩ : Slice N 1)) (by
    constructor
    · intro i j h
      simpa using congrArg Subtype.val h
    intro A
    obtain ⟨i,hi⟩ := card_eq_one.mp A.property
    exact ⟨i,Subtype.ext hi.symm⟩)

theorem noSwap (A B : Slice N D) : (A.val \ B.val).card = 0 ↔ A = B := by
  rw [card_eq_zero,sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h (by rw [A.property,B.property])),
    by rintro rfl; exact Subset.rfl⟩

theorem diagonalForm (Q : LayerOp N D) (v : ℕ) (e : Signs N) :
    typeForm Q 0 v e = ∑ A, ∑ R : Slice N v, if R.val ⊆ A.val then
      Q A A * letters (true,true) e R.val else 0 := by
  rw [typeByPair]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_eq_single A]
  · simp [wordValue,letters]
  · intro B _ h
    simp only [noSwap,Ne.symm h,and_false,↓reduceIte,sum_const_zero]
  · simp

theorem emptyForm (Q : LayerOp N D) : typeForm Q 0 0 = fun _ => Q.trace := by
  let : Unique (Slice N 0) :=
    ⟨⟨⟨∅,rfl⟩⟩,fun A => Subtype.ext (card_eq_zero.mp A.property)⟩
  funext e
  simp [diagonalForm,letters,show (default : Slice N 0).val = ∅ from rfl,Matrix.trace]

theorem starForm (Q : LayerOp N D) : typeForm Q 0 1 =
    ∑ i, stars Q i • wordValue ∅ ∅ {i} := by
  funext e
  rw [diagonalForm]
  simp_rw [← Equiv.sum_comp (oneSite N)]
  rw [sum_comm]
  simp [oneSite,Equiv.ofBijective,stars,wordValue,letters,Finset.sum_mul]

def dropLow (b : ℕ → ℕ → ℂ) (u v : ℕ) := if u = 0 ∧ v ≤ 1 then 0 else b u v

def dropSwap (b : ℕ → ℕ → ℂ) (u v : ℕ) := if u = 1 ∧ v ≤ 1 then 0 else b u v

theorem seriesSplit (Q : LayerOp N D) (b : ℕ → ℕ → ℂ) (k : ℕ) (hk : k ≤ D)
    (h : k = D → b k 1 • (typeForm Q k 1) = 0) :
    seriesForm Q b = seriesForm Q (fun u v => if u = k ∧ v ≤ 1 then 0 else b u v) +
      b k 0 • typeForm Q k 0 + b k 1 • typeForm Q k 1 := by
  funext e
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    add_assoc,← sub_eq_iff_eq_add']
  unfold seriesForm
  rw [← sum_sub_distrib,sum_eq_single k]
  · rw [← sum_sub_distrib]
    by_cases ht : k = D
    · have he := congrFun (h ht) e
      simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
      simp [ht,ht ▸ he]
    have hh : D-k+1 = (D-k-1)+1+1 := by omega
    rw [hh,sum_range_succ',sum_range_succ']
    simp only [le_refl,true_and,Nat.zero_le,↓reduceIte,zero_mul,sub_zero,
      show ∀ i : ℕ, ¬ i+1+1 ≤ 1 by intro;omega, sub_self,sum_const_zero,zero_add]
    ring
  · intro i _ hi; simp [hi]
  · simp [hk]

namespace SpectralData
variable (S : SpectralData N D j c)

theorem vanishStars (q : ℕ) : frameMap N q (typeForm S.Q 0 1) = 0 := by
  rw [starForm,map_sum]
  have he (i : Fin N) : frameMap N q (wordValue ∅ ∅ {i}) =
      onLayer q (centeredWord {i} {i} {i} ((q:ℂ)/N)) := by
    simpa using (frameWord (q := q) ({i} : Board N) {i} {i} (by simp))
  ext X Y
  simp only [map_smul,he,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,onLayer,submatrix_apply,
    centeredWord,of_apply,exchange,sdiff_self,forwardEntry,prod_singleton,Matrix.zero_apply]
  by_cases h : X.val = Y.val
  · simpa [h] using S.centeredStars Y
  simp [h]

theorem lowSeries (b : ℕ → ℕ → ℂ) (q : ℕ) :
    frameMap N q (seriesForm S.Q b) =
      frameMap N q (seriesForm S.Q (dropLow b)) + (b 0 0*S.Q.trace) • 1 := by
  have hd := S.degree
  have h := seriesSplit S.Q b 0 (Nat.zero_le _) (by intro e; omega)
  rw [h,map_add,map_add,map_smul,map_smul,S.vanishStars,smul_zero,add_zero,emptyForm,
    frameOne,smul_smul]
  rfl

end SpectralData

end Perm86.P1
