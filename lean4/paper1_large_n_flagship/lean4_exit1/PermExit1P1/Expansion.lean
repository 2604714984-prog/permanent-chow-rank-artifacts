module
public import PermExit1P1.Regroup
public import PermExit1P1.WordRecovery

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j q : ℕ} {c : ℝ}

def seriesForm (Q : LayerOp N D) (b : ℕ → ℕ → ℂ) (e : Signs N) :=
  ∑ u ∈ range (D+1), ∑ v ∈ range (D-u+1), b u v * typeForm Q u v e

theorem sumSlices (F : Board N) (f : ℕ → Board N → ℂ) :
    (∑ v ∈ range (F.card+1), ∑ R : Slice N v, if R.val ⊆ F then f v R.val else 0) =
    ∑ R ∈ F.powerset, f R.card R := by
  have h (v) : (∑ R : Slice N v, if R.val ⊆ F then f v R.val else 0) =
      ∑ R ∈ F.powerset, if R.card = v then f v R else 0 := by
    rw [← sum_filter,← sum_filter]
    refine sum_bij (fun R _ => R.val) (fun R hr => mem_filter.mpr
      ⟨mem_powerset.mpr (mem_filter.mp hr).2,R.property⟩)
      (fun _ _ _ _ he => Subtype.ext he) ?_ (fun _ _ => rfl)
    intro R hr
    obtain ⟨ht,he⟩ := mem_filter.mp hr
    exact ⟨⟨R,he⟩,mem_filter.mpr ⟨mem_univ _,mem_powerset.mp ht⟩,rfl⟩
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun R hr => ?_
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le
    (card_le_card (mem_powerset.mp hr))))]

theorem seriesPair (Q : LayerOp N D) (b : ℕ → ℕ → ℂ) :
    seriesForm Q b = ∑ A, ∑ B, ∑ R ∈ (A.val ∩ B.val).powerset,
      (b (A.val \ B.val).card R.card * Q A B) • wordValue (A.val \ B.val) (B.val \ A.val) R := by
  funext e
  simp only [seriesForm,typeByPair,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  have move (u v) : (∑ A : Slice N D, ∑ B : Slice N D, ∑ R : Slice N v,
      b u v * (if R.val ⊆ A.val ∩ B.val ∧ (A.val \ B.val).card = u then
        Q A B * wordValue (A.val \ B.val) (B.val \ A.val) R.val e else 0)) =
      ∑ A : Slice N D, ∑ B : Slice N D, if (A.val \ B.val).card = u then
        ∑ R : Slice N v, if R.val ⊆ A.val ∩ B.val then
          b u v * Q A B * wordValue (A.val \ B.val) (B.val \ A.val) R.val e else 0 else 0 := by
    refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
    by_cases h : (A.val \ B.val).card = u <;> simp [h,mul_assoc]
  simp_rw [move]
  have swap {ι : Type} (s : Finset ι) (f : ι → Slice N D → Slice N D → ℂ) :
      (∑ i ∈ s, ∑ A, ∑ B, f i A B) = ∑ A, ∑ B, ∑ i ∈ s, f i A B := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [swap (range _)]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  have ha := card_sdiff_add_card_inter A.val B.val
  rw [A.property] at ha
  rw [sum_eq_single (A.val \ B.val).card]
  · simp only [↓reduceIte,show D-(A.val \ B.val).card = (A.val ∩ B.val).card by omega]
    exact sumSlices _ (fun v R => b _ v * Q A B * wordValue _ _ R e)
  · intro u _ h; simp [Ne.symm h]
  · intro h; rw [mem_range] at h; omega

def tFactor (D : ℕ) (θ r : ℂ) (u v : ℕ) := r⁻¹ * θ^(D-(u+v))
def uFactor (D : ℕ) (θ r : ℂ) (u v : ℕ) := r⁻¹ * ((-1:ℂ)^v * (1-θ)^(D-(u+v)))

namespace SpectralData
variable (S : SpectralData N D j c)

def tCoef (q : ℕ) := tFactor D ((q:ℂ)/N) S.plus
def uCoef := uFactor D ((j:ℂ)/N) S.minus
def xCoef (u v : ℕ) := S.uCoef u v - S.tCoef j u v

theorem frameSeries (b : ℕ → ℕ → ℂ) (q : ℕ) :
    frameMap N q (seriesForm S.Q b) =
      ∑ A, ∑ B, ∑ R ∈ (A.val ∩ B.val).powerset,
        (b (A.val \ B.val).card R.card * S.Q A B) •
          onLayer q (centeredWord A.val B.val R ((q:ℂ)/N)) := by
  simp only [seriesPair,map_sum,map_smul]
  exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun R hr =>
    congrArg (_ • ·) (frameWord _ _ _ (mem_powerset.mp hr))

theorem frameT (q : ℕ) : frameMap N q (seriesForm S.Q (S.tCoef q)) = onLayer q S.T := by
  rw [S.frameSeries,(S.center ((q:ℂ)/N)).1]
  ext X Y
  simp only [onLayer,submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun R _ => ?_
  have ha := card_sdiff_add_card_inter A.val B.val
  rw [A.property] at ha
  rw [tCoef,tFactor,show D-((A.val \ B.val).card+R.card) = (A.val ∩ B.val).card-R.card by omega]
  ring

theorem frameU : frameMap N j (seriesForm S.Q S.uCoef) = S.inputU := by
  rw [S.frameSeries,inputU,(S.center ((j:ℂ)/N)).2]
  ext X Y
  simp only [onLayer,submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun R _ => ?_
  have ha := card_sdiff_add_card_inter A.val B.val
  rw [A.property] at ha
  rw [uCoef,uFactor,show D-((A.val \ B.val).card+R.card) = (A.val ∩ B.val).card-R.card by omega]
  ring

theorem frameX : frameMap N j (seriesForm S.Q S.xCoef) = S.exchangeTerm := by
  have he : seriesForm S.Q S.xCoef = seriesForm S.Q S.uCoef - seriesForm S.Q (S.tCoef j) := by
    funext e
    simp only [Pi.sub_apply,seriesForm,xCoef,sub_mul,sum_sub_distrib]
  rw [he,map_sub,S.frameU,S.frameT]
  rfl

end SpectralData

end Perm86.P1
