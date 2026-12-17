module

public import PermExit1P1.LayerTrace

@[expose] public section

open Finset Matrix Module
noncomputable section
namespace Perm86.P1


variable {N D j : ℕ} {c : ℝ}

def exchange (a b : Board N) :=
  raiseSet (a \ b) * (raiseSet (b \ a))ᴴ

def occ (X : Board N) (i : Fin N) : ℂ := if i ∈ X then 1 else 0

def centeredWord (a b R : Board N) (θ : ℂ) : Op N :=
  .of fun X Y => exchange a b X Y * ∏ i ∈ R, (occ X i - θ)

theorem factorForward (a b X Y : Board N) :
    (raiseSet a * (raiseSet b)ᴴ) X Y =
      exchange a b X Y * ∏ i ∈ a ∩ b, occ X i := by
  rw [exchange, forwardEntry,forwardEntry]
  have he : a ⊆ X ∧ b ⊆ Y ∧ X \ a = Y \ b ↔
      (a \ b ⊆ X ∧ b \ a ⊆ Y ∧ X \ (a \ b) = Y \ (b \ a)) ∧ a ∩ b ⊆ X := by
    simp only [Finset.subset_iff, Finset.ext_iff, mem_sdiff, mem_inter, ← forall_and]
    exact forall_congr' fun i => by tauto
  have hp : (∏ i ∈ a ∩ b, occ X i) = if a ∩ b ⊆ X then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun i hi => ite_eq_left (h hi)
    obtain ⟨i,hi,hi'⟩ := not_subset.mp h
    exact prod_eq_zero hi (ite_eq_right hi')
  rw [hp]
  simp only [he,ite_and]
  split_ifs <;> simp

theorem factorBackward (a b X Y : Board N) :
    ((raiseSet b)ᴴ * raiseSet a) X Y =
      exchange a b X Y * ∏ i ∈ a ∩ b, (1-occ X i) := by
  rw [exchange, backwardEntry,forwardEntry]
  have he : Disjoint b X ∧ Disjoint a Y ∧ b ∪ X = a ∪ Y ↔
      (a \ b ⊆ X ∧ b \ a ⊆ Y ∧ X \ (a \ b) = Y \ (b \ a)) ∧ Disjoint (a ∩ b) X := by
    simp only [disjoint_left, Finset.subset_iff, Finset.ext_iff, mem_sdiff, mem_inter,
      mem_union, ← forall_and]
    exact forall_congr' fun i => by tauto
  have hp : (∏ i ∈ a ∩ b, (1-occ X i)) = if Disjoint (a ∩ b) X then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun i hi => by simp [occ,disjoint_left.mp h hi]
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp h
    exact prod_eq_zero hi (by simp [occ,hi'])
  rw [hp]
  simp only [he,ite_and]
  split_ifs <;> simp

theorem expansionPair (a b : Board N) (θ : ℂ) :
    (raiseSet a * (raiseSet b)ᴴ) =
      ∑ R ∈ (a ∩ b).powerset, θ^((a ∩ b).card-R.card) • centeredWord a b R θ ∧
    ((raiseSet b)ᴴ * raiseSet a) =
      ∑ R ∈ (a ∩ b).powerset,
        ((-1:ℂ)^R.card*(1-θ)^((a ∩ b).card-R.card)) • centeredWord a b R θ := by
  constructor
  · ext X Y
    rw [factorForward]
    have e : occ X = fun i => (occ X i - θ) + θ := by ext; simp
    rw [e, Finset.prod_add, mul_sum, Matrix.sum_apply]
    refine sum_congr rfl fun R hR => ?_
    rw [Matrix.smul_apply,smul_eq_mul, centeredWord, of_apply, prod_const,
      card_sdiff_of_subset (mem_powerset.mp hR)]
    ring
  · ext X Y
    rw [factorBackward]
    have e (i) : 1-occ X i = -1*(occ X i-θ)+(1-θ) := by ring
    simp_rw [e]
    rw [Finset.prod_add, mul_sum, Matrix.sum_apply]
    refine sum_congr rfl fun R hR => ?_
    rw [Matrix.smul_apply,smul_eq_mul, centeredWord, of_apply, prod_mul_distrib,
      prod_const,prod_const,card_sdiff_of_subset (mem_powerset.mp hR)]
    ring

namespace SpectralData
variable (S : SpectralData N D j c)

def zeroLetter (t : ℂ) : ℂ :=
  ∑ a : Slice N D, ∑ b : Slice N D, if a = b then S.Q a b * t^(a.val ∩ b.val).card else 0

theorem zeroLetterEval (t : ℂ) : S.zeroLetter t = S.total * t^D := by
  unfold zeroLetter
  have card (a : Slice N D) : a.val.card = D := a.property
  simp only [sum_ite_eq,mem_univ,↓reduceIte,inter_self,card,← sum_mul]
  exact congrArg (· * t^D) S.trQ

def centeredExpansion (θ : ℂ) : Prop :=
  S.T = (S.plus:ℂ)⁻¹ • ∑ a : Slice N D, ∑ b : Slice N D,
    S.Q a b • ∑ R ∈ (a.val ∩ b.val).powerset,
      θ^((a.val ∩ b.val).card-R.card) • centeredWord a.val b.val R θ ∧
  S.U = (S.minus:ℂ)⁻¹ • ∑ a : Slice N D, ∑ b : Slice N D,
    S.Q a b • ∑ R ∈ (a.val ∩ b.val).powerset,
      ((-1:ℂ)^R.card*(1-θ)^((a.val ∩ b.val).card-R.card)) • centeredWord a.val b.val R θ

theorem center (θ : ℂ) : S.centeredExpansion θ := by
  unfold centeredExpansion
  rw [S.expandT,S.expandU]
  constructor
  · simp_rw [← fun a b => (expansionPair a b θ).1]
  · simp_rw [← fun a b => (expansionPair a b θ).2]

theorem centeredStars {q : ℕ} (X : Slice N q) :
    ∑ i : Fin N, stars S.Q i * (occ X.val i - (q:ℂ)/N) = 0 := by
  have hd := S.degree
  have hn : 0 < N := by omega
  let i₀ : Fin N := ⟨0,hn⟩
  have eq (i) : stars S.Q i = stars S.Q i₀ := S.equalStars i i₀
  have he : ∑ i, occ X.val i = (q:ℂ) := by
    unfold occ
    rw [sum_boole, show univ.filter (fun i => i ∈ X.val) = X.val by ext; simp, X.property]
  simp_rw [eq]
  rw [← mul_sum, sum_sub_distrib, he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast hn.ne'), sub_self,mul_zero]

end SpectralData

theorem twoCenters (S : SpectralData N D j c) :
    S.minus * N.choose j = S.plus * N.choose (j+D) ∧
    ∀ q ≤ N, let θ := (q:ℂ)/N
      layerTrace q S.T = (S.total:ℂ)*q.choose D / ((S.plus:ℂ)*N.choose D) ∧
      layerTrace q S.U = (S.total:ℂ)*(N-q).choose D / ((S.minus:ℂ)*N.choose D) ∧
      S.zeroLetter θ / S.plus = (S.total:ℂ)*θ^D / S.plus ∧
      S.zeroLetter (1-θ) / S.minus = (S.total:ℂ)*(1-θ)^D / S.minus ∧
      S.centeredExpansion θ := by
  refine ⟨S.balance,fun q hq => ?_⟩
  dsimp only
  exact ⟨S.traceT hq, S.traceU hq, by rw [S.zeroLetterEval], by rw [S.zeroLetterEval], S.center _⟩

end Perm86.P1
