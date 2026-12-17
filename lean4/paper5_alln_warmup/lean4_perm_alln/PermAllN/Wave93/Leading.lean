module
public import PermAllN.Wave93.DoubleArrow

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

abbrev Face (n : ℕ) := Finset (Fin n)

def wt (S : Face n) := ∑ i ∈ S, 2 ^ i.val

theorem wt_bound (S : Face n) (b : ℕ) (h : ∀ i ∈ S, i.val < b) : wt S < 2^b := by
  induction S using Finset.induction_on_max generalizing b with
  | empty => simp [wt]
  | insert a s ha ih =>
    have hn : a ∉ s := fun he => lt_irrefl _ (ha a he)
    have hs := ih a.val ha
    have hb := h a (mem_insert_self ..)
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    rw [pow_succ,wt,sum_insert hn]
    unfold wt at hs
    omega

theorem wt_inj : Function.Injective (wt (n := n)) := by
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
    intro T h
    by_contra ht
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (Ne.symm ht)
    have he : 2^i.val ≤ wt T := single_le_sum (f := fun i : Fin n => 2^i.val)
      (fun _ _ => Nat.zero_le _) hi
    rw [← h] at he
    simp [wt] at he
  | insert a s ha ih =>
    intro T h
    have hn : a ∉ s := fun he => lt_irrefl _ (ha a he)
    have he : wt (insert a s) = 2^a.val + wt s := sum_insert hn
    have h₁ := wt_bound s a.val ha
    have h₂ : ∀ b ∈ T, b.val ≤ a.val := by
      intro b hb
      have hm : 2^b.val ≤ wt T := single_le_sum (f := fun i : Fin n => 2^i.val)
        (fun _ _ => Nat.zero_le _) hb
      by_contra! ht
      have hr := Nat.pow_le_pow_right (by decide : 0 < 2) ht
      rw [pow_succ] at hr
      omega
    have hat : a ∈ T := by
      by_contra ht
      have := wt_bound T a.val (fun b hb => lt_of_le_of_ne (h₂ b hb)
        (fun e => ht ((Fin.ext e : b = a) ▸ hb)))
      omega
    have ht : wt T = 2^a.val + wt (T.erase a) := (add_sum_erase T (fun i : Fin n => 2^i.val) hat).symm
    rw [ih (by omega : wt s = wt (T.erase a)),insert_erase hat]

def Lead (x : Sq K (Fin n)) (S : Face n) :=
  x S ≠ 0 ∧ ∀ T, x T ≠ 0 → wt T ≤ wt S

def piv (U : Submodule K (Sq K (Fin n))) : Finset (Face n) := by
  classical
  exact univ.filter fun S => ∃ x ∈ U, Lead x S

theorem mem_piv (U : Submodule K (Sq K (Fin n))) (S : Face n) :
    S ∈ piv U ↔ ∃ x ∈ U, Lead x S := by
  classical
  simp [piv]

theorem piv_card (U : Submodule K (Sq K (Fin n))) : (piv U).card = finrank K U := by
  classical
  apply le_antisymm
  · choose u hu hn using fun i : piv U => (mem_piv U i).mp i.property
    have he := Six.triangular (fun i : piv U => (⟨u i,hu i⟩ : U))
      (LinearMap.id : U →ₗ[K] U)
      (fun i => (LinearMap.proj i.val).domRestrict U) (fun i => -(wt i.val : ℤ))
      (fun x hx i => by rw [show x = 0 from hx,map_zero]) (fun i => (hn i).1)
      (fun i j h => by
        rcases ((hn j).2 i.val h).eq_or_lt with he|he
        · exact .inl (Subtype.ext (wt_inj he))
        · exact .inr (by omega))
    rw [Fintype.card_coe] at he
    exact he.trans (finrank_range_le _)
  · let f := (LinearMap.pi (fun i : piv U =>
      LinearMap.proj i.val : ↥(piv U) → Sq K (Fin n) →ₗ[K] K)).domRestrict U
    have hi : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).mpr
      intro x hx
      by_contra hn
      obtain ⟨a,ha⟩ := Function.ne_iff.mp (show x.val ≠ 0 from fun e => hn (Subtype.ext e))
      obtain ⟨t,ht,hmax⟩ := exists_max_image (univ.filter (fun i => x.val i ≠ 0)) wt
        ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
      have hm := (mem_filter.mp ht).2
      exact hm (congrFun hx ⟨t,(mem_piv U t).mpr ⟨x,x.property,hm,
        fun i h => hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)⟩⟩)
    have hh := finrank_le_finrank_of_injective hi
    rwa [finrank_pi,Fintype.card_coe] at hh

theorem split_wt {S T : Face n} (h : S ⊆ T) : wt T = wt S + wt (T \ S) := by
  unfold wt
  rw [add_comm,sum_sdiff h]

theorem lead_product {x y : Sq K (Fin n)} {S T : Face n} (hx : Lead x S)
    (hy : Lead y T) (hd : Disjoint S T) : Lead (sqMul x y) (S ∪ T) := by
  have hw : wt (S ∪ T) = wt S + wt T := sum_union hd
  constructor
  · rw [sqMul_apply,sum_eq_single_of_mem S (mem_powerset.mpr subset_union_left)]
    · rw [union_sdiff_cancel_left hd]
      exact mul_ne_zero hx.1 hy.1
    intro R hr hn
    by_contra he
    have a := hx.2 R (left_ne_zero_of_mul he)
    have b := hy.2 _ (right_ne_zero_of_mul he)
    have c := split_wt (mem_powerset.mp hr)
    exact hn (wt_inj (by omega))
  · intro R hr
    rw [sqMul_apply] at hr
    obtain ⟨V,hv,he⟩ := exists_ne_zero_of_sum_ne_zero hr
    have a := hx.2 V (left_ne_zero_of_mul he)
    have b := hy.2 _ (right_ne_zero_of_mul he)
    have c := split_wt (mem_powerset.mp hv)
    omega

end PermAllN.Wave93
