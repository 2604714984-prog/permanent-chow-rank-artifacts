module

public import PermExit1P1.Fourth

@[expose] public section

open Finset Matrix Module
noncomputable section
namespace Perm86.P1


variable {N s k : ℕ}

def permute (σ : Equiv.Perm (Fin N)) (s : ℕ) : Equiv.Perm (Slice N s) where
  toFun A := ⟨A.val.map σ.toEmbedding, by rw [card_map,A.property]⟩
  invFun A := ⟨A.val.map σ.symm.toEmbedding, by rw [card_map,A.property]⟩
  left_inv A := Subtype.ext (by ext i; simp [mem_map_equiv])
  right_inv A := Subtype.ext (by ext i; simp [mem_map_equiv])

def sw (i j : Fin N) (S : Slice N s) := permute (Equiv.swap i j) s S

theorem swapTwice (i j : Fin N) (S : Slice N s) : sw i j (sw i j S) = S := by
  apply Subtype.ext
  ext a
  simp [sw,permute,mem_map_equiv]

def diff (x : ArrayAt N s) (i j : Fin N) (S : Slice N s) := x S - x (sw i j S)

theorem permuteBlock (σ : Equiv.Perm (Fin N)) {x : ArrayAt N s} (hx : x ∈ block N s k) :
    (fun S => x (permute σ s S)) ∈ block N s k := by
  obtain ⟨c,hc,rfl⟩ := hx
  refine ⟨fun A => c (permute σ k A),?_,?_⟩
  · by_cases he : k = 0
    · simp [harmonic,he]
    simp only [harmonic,he,↓reduceIte] at hc ⊢
    change (inc N (k-1) k)ᵀ *ᵥ c = 0 at hc
    change (inc N (k-1) k)ᵀ *ᵥ (fun A => c (permute σ k A)) = 0
    funext T
    have h := congrFun hc (permute σ (k-1) T)
    simp only [mulVec,dotProduct,transpose_apply,inc,of_apply,Pi.zero_apply] at h ⊢
    rw [← Equiv.sum_comp (permute σ k)] at h
    simpa only [permute,Equiv.coe_fn_mk,map_subset_map] using h
  · funext T
    simp only [mulVecLin_apply,mulVec,dotProduct,inc,of_apply]
    conv_rhs => rw [← Equiv.sum_comp (permute σ k)]
    simp only [permute,Equiv.coe_fn_mk,map_subset_map]

theorem diffBlock {x : ArrayAt N s} (hx : x ∈ block N s k) (i j : Fin N) :
    diff x i j ∈ block N s k :=
  Submodule.sub_mem _ hx (permuteBlock (Equiv.swap i j) hx)

theorem pairSum (x y : ArrayAt N s) (i j : Fin N) :
    diff x i j ⬝ᵥ diff y i j = 2*(x ⬝ᵥ diff y i j) := by
  have h := Equiv.sum_comp (permute (Equiv.swap i j) s)
    (fun S => x S * diff y i j S)
  change ∑ S, x (sw i j S) * diff y i j (sw i j S) = _ at h
  simp only [diff,swapTwice] at h
  unfold dotProduct diff
  simp only [mul_sub,sub_mul,sum_sub_distrib] at h ⊢
  linarith

theorem swapCharacter {S T : Slice N s} (hne : S ≠ T) (i j : Fin N) :
    sw i j S = T ↔
    (S.val \ T.val = {i} ∧ T.val \ S.val = {j}) ∨
    (S.val \ T.val = {j} ∧ T.val \ S.val = {i}) := by
  have h (a) : a ∈ (sw i j S).val ↔ Equiv.swap i j a ∈ S.val := by
    simp [sw,permute,mem_map_equiv]
  constructor
  · rintro rfl
    have sep : (i ∈ S.val ∧ j ∉ S.val) ∨ (j ∈ S.val ∧ i ∉ S.val) := by
      by_contra he
      apply hne
      apply Subtype.ext
      ext a
      rw [h,Equiv.swap_apply_def]
      split_ifs <;> grind
    rcases sep with he|he
    · left
      constructor <;> ext a <;> rw [mem_sdiff,mem_singleton,h,Equiv.swap_apply_def] <;>
        split_ifs <;> grind
    · right
      constructor <;> ext a <;> rw [mem_sdiff,mem_singleton,h,Equiv.swap_apply_def] <;>
        split_ifs <;> grind
  · intro he
    apply Subtype.ext
    ext a
    simp only [Finset.ext_iff,mem_sdiff,mem_singleton] at he
    rw [h,Equiv.swap_apply_def]
    split_ifs <;> grind

theorem swapCount (hs : s < N) (y : ArrayAt N s) (S T : Slice N s) :
    ∑ i : Fin N, ∑ j : Fin N, (if sw i j S = T then y S-y T else 0) =
      2 * (laplacian N s S T * (y T-y S)) := by
  by_cases he : S = T
  · subst T; simp
  rw [johnsonEntry hs,ite_eq_right he]
  have h := card_sdiff_add_card S.val T.val
  have h' := card_sdiff_add_card T.val S.val
  rw [T.property] at h
  rw [S.property,union_comm] at h'
  simp only [swapCharacter he]
  split_ifs with ht
  · obtain ⟨a,ha⟩ := card_eq_one.mp (show (S.val \ T.val).card = 1 by omega)
    obtain ⟨b,hb⟩ := card_eq_one.mp (show (T.val \ S.val).card = 1 by omega)
    have hn : a ≠ b := by
      have h1 := mem_sdiff.mp (show a ∈ S.val \ T.val by simp [ha])
      have h2 := mem_sdiff.mp (show b ∈ T.val \ S.val by simp [hb])
      grind
    simp only [ha,hb,singleton_inj]
    have ew (i j : Fin N) : (if a = i ∧ b = j ∨ a = j ∧ b = i then y S-y T else 0) =
        (if a = i then if b = j then y S-y T else 0 else 0) +
        (if b = i then if a = j then y S-y T else 0 else 0) := by
      split_ifs <;> grind
    simp_rw [ew,sum_add_distrib,sum_ite_irrel]
    simp
    ring
  · have hn (i : Fin N) : S.val \ T.val ≠ {i} := by
      intro he'
      rw [he',card_singleton] at h
      omega
    simp [hn]

theorem sumDiff (hs : s < N) (y : ArrayAt N s) (S : Slice N s) :
    ∑ i, ∑ j, diff y i j S = 2*(laplacian N s *ᵥ y) S := by
  have e := sum_congr (s₁ := univ) rfl (fun T _ => swapCount hs y S T)
  rw [sum_comm] at e
  conv_lhs at e => arg 2; ext i; rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,↓reduceIte,← Finset.mul_sum,mul_sub,sum_sub_distrib,
    ← Finset.sum_mul] at e
  have hz := congrFun (blockEigen (Nat.zero_le s) (by omega : 0+s ≤ N) (degreeZero hs.le)) S
  simp [eigen,mulVec,dotProduct] at hz
  simpa [diff,hz,mulVec,dotProduct] using e

theorem swapEnergy (hs : s < N) (x y : ArrayAt N s) :
    ∑ i, ∑ j, (diff x i j ⬝ᵥ diff y i j) = 4*(x ⬝ᵥ laplacian N s *ᵥ y) := by
  have ht : ∑ i, ∑ j, diff y i j = (2:ℝ) • (laplacian N s *ᵥ y) := by
    ext S
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sumDiff hs]
  simp only [pairSum,← Finset.mul_sum,← dotProduct_sum,ht,dotProduct_smul,smul_eq_mul]
  ring

end Perm86.P1
