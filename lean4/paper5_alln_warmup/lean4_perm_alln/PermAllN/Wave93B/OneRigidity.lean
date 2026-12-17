module
public import PermAllN.Wave93B.Ranks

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

theorem unique_pure {a : ℕ} (hg : piv Y = good t B a) {e : V K n}
    (he : Supported t B a e) (hy : e ∈ Y) : e=0 := by
  have h := reserve (le_of_eq hg.symm)
  rw [← hg,piv_card] at h
  have h0 := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left h) : finrank K (remainder Y t B a) = 0)
  exact (show e ∈ (⊥ : Submodule K (V K n)) from h0 ▸ remainder_mem hy he)

theorem one_lift (_ht : t ∉ B) (hg : piv A = good t B 1) (ha : ∀ x ∈ A, Homog 1 x) (i : Fin n) :
    ∃ c : K, z K i + c • z K t ∈ A := by
  obtain ⟨e,he,h⟩ := split_off (le_of_eq hg.symm) ha (z_hom i)
  have eq : e = e {t} • z K t := by
    funext S
    by_cases hh : S={t}
    · simp [hh,z,unit]
    have hz : e S=0 := by
      by_contra h
      obtain ⟨U,hU,rfl⟩ := mem_image.mp (he _ h)
      have h0 := card_eq_zero.mp (show U.card=0 from (mem_powersetCard.mp hU).2)
      exact hh (by rw [h0];rfl)
    simp [hz,z,unit,hh]
  exact ⟨-e {t},by rw [neg_smul,← sub_eq_add_neg,← eq];exact h⟩

theorem one_rigid (ht : t ∉ B) (hb : B.card=8) (hg : piv A = good t B 1)
    (ha : ∀ x ∈ A, Homog 1 x) (hy : piv Y = good t B 2) (hh : ∀ x ∈ Y, Homog 2 x)
    (ho : ∀ x ∈ A, ∀ q ∈ Y, x ⋄ q ∈ O)
    (hd : finrank K (remainder O t B 3) < 6) :
    ∃ c : Fin n → K, (∀ i, z K i + c i • z K t ∈ A) ∧
      ∀ i j, (z K i + c i • z K t) ⋄ (z K j + c j • z K t) ∈ Y := by
  choose c hu using one_lift ht hg ha
  let v := fun i => z K i + c i • z K t
  have h (i j) : Homog 2 (v i ⋄ v j) := (ha _ (hu i)).prod (ha _ (hu j))
  choose D hp hq using fun i j => split_off (le_of_eq hy.symm) hh (h i j)
  have hs (i j) : D i j = D j i := by
    apply sub_eq_zero.mp
    refine unique_pure hy (pure_sub (hp i j) (hp j i)) ?_
    have he := Y.sub_mem (hq j i) (hq i j)
    rw [sqMul_comm (v j)] at he
    simpa only [sub_sub_sub_cancel_left] using he
  have hx (i j k) : D i j ⋄ z K k - D i k ⋄ z K j ∈ O := by
    have e := O.sub_mem (ho _ (hu j) _ (hq i k)) (ho _ (hu k) _ (hq i j))
    rw [map_sub,map_sub,← sqMul_assoc,← sqMul_assoc,sqMul_comm (v j) (v i),
      sqMul_comm (v k) (v i),sqMul_assoc,sqMul_assoc,sqMul_comm (v k) (v j),
      sub_sub_sub_cancel_left,sqMul_comm (v k),sqMul_comm (v j),
      offset_prod ht (hp i j) (show v k = z K k + c k • z K t by rfl),
      offset_prod ht (hp i k) (show v j = z K j + c j • z K t by rfl)] at e
    exact e
  have hd' (i j k) (hk : k ∈ B) : Supported t B 3 (D i j ⋄ z K k) :=
    prod_free ht (hp i j) (singleton_subset_iff.mpr hk) (card_singleton _)
  have hz := no_square_error ht hb hd hp hs
    (fun i j k hk he => remainder_mem (by simpa [he] using hx i j k) (hd' i j k hk))
    (fun i j k hj hk => remainder_mem (hx i j k) (pure_sub (hd' i j k hk) (hd' i k j hj)))
  exact ⟨c,hu,fun i j => by simpa only [hz,sub_zero] using hq i j⟩

end Star

end PermAllN.Wave93B

