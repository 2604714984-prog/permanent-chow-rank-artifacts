module

public import PermExit1.F3Nested
public import PermExit1.F3Pieces

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Finset LinearMap Module Bridge

variable {K : Type*} [Field K] {n : ℕ}

def touch (K : Type*) [Field K] (S : Sites n) : Sq K (Fin n) →ₗ[K] Sq K (Fin n) :=
  LinearMap.pi fun T ↦ if Disjoint T S then 0 else LinearMap.proj T

def touchRank (S : Sites n) (W : Ambient K n) := finrank K (W.map (touch K S))

def projectAway (H : Sites n) (W : Ambient K n) := W.map (peel K H ∅)

theorem edgeTouch (W : Space K n 2) (S T : Sites n) :
    rankEdges W S T ≤ touchRank S (graded W) := by
  let f := Bridge.select K (fun a : edges S T ↦ a.val.val)
  have he : ((graded W).map (touch K S)).map f =
      W.map (Bridge.select K (Subtype.val : ↥(edges S T) → _)) := by
    rw [graded,← Submodule.map_comp,← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    funext a
    change touch K S (embedLayer x) a.val.val = x a.val
    rw [touch,pi_apply,ite_eq_right (mem_filter.mp a.property).2.2,proj_apply,embedLayer_sub]
  unfold rankEdges touchRank
  rw [← he]
  exact Submodule.finrank_map_le _ _

def rowLoss (K : Type*) [Field K] (R : Sites n) :=
  Bridge.select K (fun a : ↥R × Fin n ↦ ({a.1.val,a.2} : Sites n))

theorem lossKernel (W : Space K n 2) (R : Sites n) :
    graded W ⊓ ker (rowLoss K R) ≤ pure R (graded W) := by
  rintro x ⟨hx,hz⟩
  refine ⟨hx,?_⟩
  change rowLoss K R x = 0 at hz
  rw [sq_expand x]
  apply Submodule.sum_mem
  intro S _
  by_cases h : Disjoint S R
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S,h,rfl⟩)
  suffices he : x S = 0 by rw [he,zero_smul];exact Submodule.zero_mem _
  by_cases hs : S.card = 2
  · obtain ⟨i,hi,hr⟩ := not_disjoint_iff.mp h
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (S.erase i).card = 1 by
      rw [card_erase_of_mem hi,hs])
    have he : S = {i,j} := by rw [← hj,insert_erase hi]
    rw [he]
    exact congrFun hz (⟨i,hr⟩,j)
  obtain ⟨v,_,rfl⟩ := hx
  exact embedLayer_ne _ _ hs

theorem lossDim (W : Space K n 2) (R : Sites n) :
    finrank K (graded W) ≤ R.card*n + finrank K (pure R (graded W)) := by
  have h := restrict_rank_add (rowLoss K R) (graded W)
  have hl := Submodule.finrank_le (range ((rowLoss K R).domRestrict (graded W)))
  rw [finrank_pi,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at hl
  rw [← h]
  exact Nat.add_le_add hl (Submodule.finrank_mono (lossKernel W R))

theorem touchLoss (W : Space K n 2) (R S T : Sites n) :
    rankEdges W S T ≤ R.card*n + touchRank S (pure R (graded W)) := by
  apply (edgeTouch W S T).trans
  have h := restrict_rank_add (touch K S) (graded W)
  have g := restrict_rank_add (touch K S) (pure R (graded W))
  have hle := Submodule.finrank_mono (show pure R (graded W) ⊓ ker (touch K S) ≤
      graded W ⊓ ker (touch K S) from inf_le_inf_right _ inf_le_left)
  unfold rk at h g
  rw [range_domRestrict] at h g
  have ht := lossDim W R
  unfold touchRank
  omega

theorem touchUnion (W : Ambient K n) (H S : Sites n) :
    touchRank (H ∪ S) W ≤ touchRank H W + touchRank S (projectAway H W) := by
  have h : W.map (touch K (H ∪ S)) ≤
      W.map (touch K H) ⊔ (projectAway H W).map (touch K S) := by
    rintro _ ⟨x,hx,rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨_,⟨x,hx,rfl⟩,_,⟨_,⟨x,hx,rfl⟩,rfl⟩,?_⟩
    funext T
    by_cases a : Disjoint T H <;> by_cases b : Disjoint T S <;>
      simp [touch,peel_apply,a,b]
  have he := Submodule.finrank_sup_add_finrank_inf_eq (W.map (touch K H))
    ((projectAway H W).map (touch K S))
  exact (Submodule.finrank_mono h).trans ((Nat.le_add_right _ _).trans_eq he)


variable (L : Parent K n) (n2 : 2 ≤ n) (R : Sites n) (c : ℚ)

theorem nestedSimple [CharZero K] (S T : Sites n) (hs : S ⊆ T) :
    localWidth L S * localWidth L T ≤ 4 * (rankEdges (J_i L n2) S T + S.card) := by
  have h := nestedQuad12 L n2 S T hs
  have ht : localWidth L S ≤ localWidth L T :=
    Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (show (↑S : Set (Fin n)) ⊆ (↑T : Set (Fin n)) from fun _ h ↦ hs h)))
  have hm := Nat.mul_le_mul_left (localWidth L S) ((Nat.sub_le _ 1).trans ht)
  rw [Nat.choose_two_right] at h
  omega

theorem preliminary [CharZero K] (hc : 0 < c ∧ c ≤ 1)
    (hw : ∀ S : Sites n, c * (S.card : ℚ) ≤ localWidth L S)
    (ht : 2*R.card ≤ n) (hn : 16 ≤ c^2*n) (S : Sites n) (hs : S ⊆ Rᶜ) :
    c^2/16*n*S.card ≤ (R.card:ℚ)*n + touchRank S (pure R (graded (J_i L n2))) := by
  have ha : c * S.card * (c * (Rᶜ).card) ≤
      (localWidth L S : ℚ) * localWidth L Rᶜ :=
    mul_le_mul (hw S) (hw Rᶜ) (by have := hc.1;positivity) (by positivity)
  have hb : (localWidth L S : ℚ) * localWidth L Rᶜ ≤
      4 * ((rankEdges (J_i L n2) S Rᶜ : ℚ) + S.card) := by
    exact_mod_cast nestedSimple L n2 S Rᶜ hs
  have hd : (rankEdges (J_i L n2) S Rᶜ : ℚ) ≤
      (R.card:ℚ)*n + touchRank S (pure R (graded (J_i L n2))) := by
    exact_mod_cast touchLoss (J_i L n2) R S Rᶜ
  have ht' : (n:ℚ) ≤ 2*((Rᶜ).card:ℚ) := by
    exact_mod_cast (show n ≤ 2*(Rᶜ).card by rw [card_compl,Fintype.card_fin];omega)
  have h₁ := mul_le_mul_of_nonneg_right ht' (show 0 ≤ c^2*S.card by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hn (show (0:ℚ) ≤ S.card by positivity)
  linarith

theorem quadException19 [CharZero K] (hc : 0 < c ∧ c ≤ 1)
    (hw : ∀ S : Sites n, c * (S.card : ℚ) ≤ localWidth L S)
    (t : ℕ) (ht : t = R.card ∧ 2*t ≤ n) (hn : 16 ≤ c^2*n) :
    let c₃ : ℚ := c^2/16
    ∃ H ⊆ Rᶜ, c₃ * H.card ≤ 2*t ∧ ∀ S ⊆ (R∪H)ᶜ,
      c₃*n*S.card/2 ≤ touchRank S (projectAway H (pure R (graded (J_i L n2)))) := by
  intro c₃
  let W := pure R (graded (J_i L n2))
  let F := fun A : Sites n ↦ c₃*n*A.card/2 - touchRank A W
  obtain ⟨H,hH,hmax⟩ := exists_max_image (Rᶜ).powerset F ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have hh := mem_powerset.mp hH
  refine ⟨H,hh,?_,?_⟩
  · have hp : c₃*n*H.card ≤ (t:ℚ)*n + touchRank H W := by
      rw [ht.1]
      exact preliminary L n2 R c hc hw (ht.1 ▸ ht.2) hn H hh
    have hz := hmax ∅ (mem_powerset.mpr (empty_subset _))
    have he : touch K (∅ : Sites n) = 0 := by
      apply LinearMap.ext
      intro x
      funext S
      simp [touch]
    have ht0 : touchRank ∅ W = 0 := by simp [touchRank,he]
    dsimp [F] at hz
    rw [ht0] at hz
    have hpos : 0 < (n:ℚ) := by
      by_contra! h
      have hg := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) h
      linarith
    apply le_of_mul_le_mul_right _ hpos
    push_cast at hz
    linarith
  · intro S hs
    have hs' := subset_compl_iff_disjoint_right.mp hs
    rw [disjoint_union_right] at hs'
    have hz := hmax (H ∪ S) (mem_powerset.mpr
      (union_subset hh (subset_compl_iff_disjoint_right.mpr hs'.1)))
    have hu : (touchRank (H ∪ S) W : ℚ) ≤
        touchRank H W + (touchRank S (projectAway H W) : ℚ) := by exact_mod_cast touchUnion W H S
    dsimp [F] at hz
    rw [card_union_of_disjoint hs'.2.symm,Nat.cast_add] at hz
    change c₃*n*S.card/2 ≤ (touchRank S (projectAway H W) : ℚ)
    linarith

end PermExit1.F3
