module
public import PermAllN.Wave93B.Rows
public import PermAllN.Wave93B.Selection

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Ferrers
variable {F : Finset (Box 11)}
theorem estimate (hf : ∀ u ∈ F, u.1.card=7 ∧ u.2.card=7)
    (r : ℕ) (S R : Finset (Face 11)) (m : ℕ)
    (hr : ∑ A ∈ R, (rowB F A).card = r) (hd : Disjoint S R)
    (hs : ∀ A ∈ S, m ≤ (rowB F A).card) (hx : ∀ A ∈ R, (rowB F A).card ≤ m)
    (hi : S.card*m+r ≤ 126) (hm : 0 < m) (hn : m ≤ 126) :
    bound S.card m r ≤ credit F 2 S.card m + credit F 4 S.card m +
      credit F 6 S.card m + credit F 0 S.card m := by
  induction r using Nat.strong_induction_on generalizing S R m with
  | ind r ih =>
    by_cases he : r=0
    · rw [he];exact Nat.zero_le _
    obtain ⟨A,hA,ha⟩ := exists_max_image R (fun a => (rowB F a).card)
      (nonempty_iff_ne_empty.mpr (by rintro rfl;simp at hr;omega))
    let x := (rowB F A).card
    have hxm : x ≤ m := hx _ hA
    have hxp : 0 < x := by
      by_contra! h
      have e : ∑ a ∈ R, (rowB F a).card = 0 :=
        sum_eq_zero fun a h' => Nat.eq_zero_of_le_zero ((ha a h').trans h)
      omega
    have hsum : x + ∑ a ∈ R.erase A, (rowB F a).card = r :=
      (add_sum_erase R _ hA).trans hr
    have hnot : A ∉ S := fun h => disjoint_left.mp hd h hA
    have hh : (insert A S).card=S.card+1 := card_insert_of_notMem hnot
    have hnew : ∀ B ∈ insert A S, x ≤ (rowB F B).card := by
      intro B hb
      rcases mem_insert.mp hb with rfl|h
      · exact le_rfl
      exact hxm.trans (hs B h)
    have ht : S.card < 126 := by have := Nat.mul_le_mul_left S.card hm;omega
    have hcost (t : ℕ) (hc : chosen t) :
        part S.card x t + credit F t (insert A S).card x ≤ credit F t S.card m := by
      have he' : t ≤ 7 := by unfold chosen at hc;omega
      obtain ⟨U,hu,hu'⟩ := board_rows hf he' (insert A S) hxp hnew (by omega)
      obtain ⟨V,hv,hv'⟩ := board_rows hf he' S hm hs ht.le
      rw [hh] at hu ⊢
      exact upgrade hc ht hxm hn V hv hv' U hu hu'
    have hi' : (insert A S).card*x+(r-x) ≤ 126 := by
      rw [hh,Nat.add_mul,one_mul]
      have := Nat.mul_le_mul_left S.card hxm
      omega
    have eh := ih (r-x) (by omega) (insert A S) (R.erase A) x (by omega)
      (disjoint_left.mpr (by
        intro B hb h
        exact (mem_insert.mp hb).elim (mem_erase.mp h).1
          (fun he => disjoint_left.mp hd he (mem_erase.mp h).2)))
      hnew (fun _ h => ha _ (mem_erase.mp h).2) hi' hxp (hxm.trans hn)
    have e := put_row hxp hxm (by omega : x ≤ r) hi
    rw [← hh] at e
    unfold cost at e
    have := hcost 2 (by unfold chosen;omega)
    have := hcost 4 (by unfold chosen;omega)
    have := hcost 6 (by unfold chosen;omega)
    have := hcost 0 (by unfold chosen;omega)
    omega

theorem floor126 {G : Finset (Box 11)} (hf : ∀ u ∈ G, u.1.card=7 ∧ u.2.card=7)
    (hc : 126 ≤ G.card) :
    10000 ≤ (SubBoards G 2).card + (SubBoards G 4).card +
      (SubBoards G 6).card + (SubBoards G 0).card := by
  obtain ⟨F,hg,he⟩ := exists_subset_card_eq hc
  have h (A) (_ : A ∈ univ) : (rowB F A).card ≤ 126 := by
    rw [← he,← row_sum]
    exact single_le_sum (f := fun a => (rowB F a).card) (fun _ _ => Nat.zero_le _) (mem_univ A)
  have e := estimate (fun u hu => hf _ (hg hu)) 126 ∅ univ 126 ((row_sum _).trans he)
    (by simp) (by simp) h (by simp) (by decide) (by decide)
  rw [card_empty,start] at e
  have aux (t : ℕ) : credit F t 0 126 ≤ (SubBoards G t).card := by
    apply (credit_le _ _ _ _).trans
    apply card_le_card
    intro B hb
    obtain ⟨hs,u,hu,hx,hy⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hs,u,hg hu,hx,hy⟩
  exact e.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (aux 2) (aux 4)) (aux 6)) (aux 0))

end Ferrers

end PermAllN.Wave93B

