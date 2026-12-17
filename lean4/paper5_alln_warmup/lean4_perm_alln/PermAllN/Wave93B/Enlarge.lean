module
public import PermAllN.Wave93B.TwoPlane

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

variable {A Y O : Submodule K (V K n)}
open Submodule

theorem square_budget {e : ℕ} (ha : A ≤ Y) (hd : finrank K Y ≤ finrank K A + e)
    (he : e ≤ 1) (hc : PairingIn A Y O) :
    ∃ R : Submodule K (V K n), PairingIn Y Y R ∧ finrank K R ≤ finrank K O+e := by
  by_cases hy : Y ≤ A
  · exact ⟨O,fun _ h => hc _ (hy h),Nat.le_add_right ..⟩
  have hnot : ¬ ∀ q ∈ Y, q ∈ A := fun h => hy fun _ => h _
  push Not at hnot
  obtain ⟨q,hq,hn⟩ := hnot
  let S := A ⊔ K ∙ q
  have hs : S ≤ Y := sup_le ha (by
    apply Submodule.span_le.mpr
    rintro x (rfl : x=q)
    exact hq)
  have hgt : finrank K A < finrank K S := by
    by_contra! h
    have h' : A=S := eq_of_le_of_finrank_le le_sup_left h
    exact hn (h'.symm ▸ (show q ∈ S from (le_sup_right : K ∙ q ≤ S) (mem_span_singleton_self q)))
  have heq : S=Y := eq_of_le_of_finrank_le hs (by omega)
  have hv : e=1 := by have := finrank_mono hs;omega
  let R := O ⊔ K ∙ (q ⋄ q)
  refine ⟨R,?_,?_⟩
  · intro x hx y hy
    have hy' := hy
    rw [← heq] at hx hy
    obtain ⟨a,ha',u,hu,rfl⟩ := mem_sup.mp hx
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hu
    rw [map_add sqMul,LinearMap.add_apply,map_smul sqMul,LinearMap.smul_apply]
    apply R.add_mem ((le_sup_left : O ≤ R) (hc _ ha' _ hy'))
    apply R.smul_mem
    obtain ⟨b,hb,v,hv,rfl⟩ := mem_sup.mp hy
    obtain ⟨c',rfl⟩ := mem_span_singleton.mp hv
    rw [map_add,map_smul,sqMul_comm q b]
    exact R.add_mem ((le_sup_left : O ≤ R) (hc _ hb _ hq))
      (R.smul_mem _ ((le_sup_right : K ∙ (q ⋄ q) ≤ R) (mem_span_singleton_self _)))
  rw [hv]
  have hz : finrank K ↥(K ∙ (q ⋄ q)) ≤ 1 := by
    by_cases h : q ⋄ q = 0
    · rw [h,Submodule.span_singleton_eq_bot.mpr rfl,finrank_bot];omega
    exact (finrank_span_singleton h).le
  exact (Nat.le_add_right (finrank K R) (finrank K ↥(O ⊓ K ∙ (q ⋄ q)))).trans
    ((finrank_sup_add_finrank_inf_eq O _).le.trans (Nat.add_le_add_left hz _))

theorem gap_count (O : Submodule K (V K n)) (t : Fin n) (B : Face n) :
    (piv O \ good t B 4).card + (good t B 4).card =
      finrank K O + (good t B 4 \ piv O).card := by
  have e := card_sdiff_add_card_inter (piv O) (good t B 4)
  have h := card_sdiff_add_card_inter (good t B 4) (piv O)
  rw [inter_comm] at h
  rw [← piv_card]
  omega

set_option maxHeartbeats 1500000 in
theorem algebraic_budget [CharZero K] {P : Parent K n} {p q : ℕ}
    (hn : (n=10 ∧ p=14 ∧ q=3) ∨ (n=11 ∧ p=6 ∧ q=1))
    (ht : t ∉ B) (hb : B.card=n-3)
    (hh : piv (imageY P) = good t B 2)
    (ha : ∀ S ∈ piv (A ⊔ imageY P), S.card=2)
    (hc : PairingIn A (imageY P) O)
    (hm : (good t B 4 \ piv O).card ≤ 2*(n-10))
    (hf : finrank K A ≤ (n-1).choose 2+2)
    (hf' : (n-1).choose 2+2 ≤ finrank K A + (n-10))
    (hw : q*finrank K O < p*finrank K A) :
    finrank K (localX P 4) ≤ finrank K O+(n-10) := by
  have h2 := good_card ht (by decide : 0 < 2)
  have h4 := good_card ht (by decide : 0 < 4)
  rw [hb,← hh,piv_card] at h2
  rw [hb] at h4
  have he := gap_count O t B
  have hi : A ≤ imageY P := by
    apply force_inside ht hh hc ha
    rw [hb]
    rcases hn with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      norm_num [Nat.choose] at h4 hf ⊢ <;> omega
  have hle : finrank K (imageY P) = (n-1).choose 2+2 := by
    rcases hn with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> norm_num [Nat.choose] at h2 ⊢ <;> omega
  have ec : (n-1).choose 2+2 - finrank K A ≤ n-10 := by omega
  have hy' : finrank K (imageY P) ≤ finrank K A + ((n-1).choose 2+2 - finrank K A) := by omega
  obtain ⟨R,hr,hc'⟩ := square_budget hi hy' (by omega) hc
  have hsub : good t B 4 ⊆ piv R := by
    have h := paired_piv hr
    rw [hh] at h
    exact extend ht (by decide : 0 < 2) (Subset.refl _) h
  have hd := reserve (U:=R) hsub
  have hd' : Flat B (remainder R t B 4) := by
    refine ⟨by omega,?_,?_⟩ <;> rcases hn with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      norm_num [Nat.choose] at h4 hf hc' ⊢ <;> omega
  exact (finrank_mono (actual_four ht hd' hh hr)).trans (hc'.trans (by omega))

end Star

end PermAllN.Wave93B

