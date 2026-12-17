module
public import PermAllN.Wave93B.Tip

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {F O : Finset (Face n)}
set_option maxHeartbeats 3000000
def weakNum (m r k p q : ℕ) :=
  let a := cascade m (m-2) (m-4) r
  let b := max (m.choose 3 - (m-k).choose 3)
    (m.choose 3 - (m-2).choose 3 - 2*(m.choose 2-r))
  q*(a+b) < p*(r+k) → m.choose 4 ≤ a ∧ m.choose 2-r ≤ m-9 ∧
    r+k ≤ m.choose 2+2 ∧ m.choose 2+2 ≤ r+k+(m-9)

theorem weak_num {m p q : ℕ}
    (hn : (m=9 ∧ p=14 ∧ q=3) ∨ (m=10 ∧ p=6 ∧ q=1)) {r k}
    (hr : r ≤ m.choose 2) (hk : k ≤ m) : weakNum m r k p q := by
  have he : (List.range (m.choose 2+1)).all (fun a =>
      (List.range (m+1)).all (fun b =>
        let u := cascade m (m-2) (m-4) a
        let v := max (m.choose 3 - (m-b).choose 3)
          (m.choose 3 - (m-2).choose 3 - 2*(m.choose 2-a))
        decide (q*(u+v) < p*(a+b) → m.choose 4 ≤ u ∧ m.choose 2-a ≤ m-9 ∧
          a+b ≤ m.choose 2+2 ∧ m.choose 2+2 ≤ a+b+(m-9)))) = true := by
    rcases hn with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel
  unfold weakNum
  dsimp only
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp he r
    (List.mem_range.mpr (by omega))) k (List.mem_range.mpr (by omega)))

theorem weak_pair {p q : ℕ}
    (hn : (n=10 ∧ p=14 ∧ q=3) ∨ (n=11 ∧ p=6 ∧ q=1))
    (ht : t ∉ B) (hb : B.card=n-3) (hf : ∀ S ∈ F, S.card=2)
    (hc : Covers F (good t B 2) O) (hw : q*O.card < p*F.card) :
    (n-1).choose 4 ≤ (base t O).card ∧ (absent t F 2).card ≤ n-10 ∧
    F.card ≤ (n-1).choose 2+2 ∧ (n-1).choose 2+2 ≤ F.card+(n-10) := by
  let m := n-1
  have hr : (base t F).card ≤ m.choose 2 := by simpa [m] using card_le_card (base_sub t hf)
  have hk : (tip t F).card ≤ m := by
    rw [← nbr_card t hf]
    simpa [m] using card_le_card (nbr_sub t hf)
  have ho := outside (by omega) ht hf hc
  have hu := tip_first ht hf hc
  have hv := tip_second (a:=2) ht hc
  rw [absent_card t hf,hb,show n-1-(n-3)=2 by omega] at hv
  have hv' : m.choose 3 - (m-2).choose 3 - 2*(m.choose 2-(base t F).card) ≤ (tip t O).card := by
    unfold m
    rw [show n-1-2=n-3 by omega]
    norm_num only [Nat.reduceAdd] at hv
    omega
  have h' := weak_num (p:=p) (q:=q) (by unfold m;omega) hr hk
  unfold weakNum at h'
  dsimp only at h'
  rw [← parts t O,← parts t F] at hw
  have he := h' (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add ho
    (max_le (Nat.sub_le_iff_le_add.mpr hu) hv'))) hw)
  rw [absent_card t hf,← parts t F,show n-10=m-9 by unfold m;omega]
  exact ⟨he.1.trans ho,he.2⟩

theorem missing_good {a : ℕ} (ht : t ∉ B) (hc : Covers F (good t B 2) O)
    (ho : ∀ S ∈ O, S.card=a+2) (h : (n-1).choose (a+2) ≤ (base t O).card) :
    (good t B (a+2) \ O).card ≤ (n-1-B.card)*(absent t F a).card := by
  let R := univ.erase t
  let P := R \ B
  let E := (P ×ˢ absent t F a).image (fun w => ({t,w.1} : Face n) ∪ w.2)
  have hr : R.card=n-1 := by simp [R]
  have hb : B ⊆ R := fun x hx => mem_erase.mpr ⟨by grind,mem_univ _⟩
  have hp : P.card=n-1-B.card := by rw [show P=R \ B from rfl,card_sdiff_of_subset hb,hr]
  have he : E.card ≤ (n-1-B.card)*(absent t F a).card := by
    apply card_image_le.trans
    rw [card_product,hp]
  have hu : base t O = R.powersetCard (a+2) :=
    eq_of_subset_of_card_le (base_sub t ho) (by rw [card_powersetCard,hr];exact h)
  apply le_trans _ he
  apply card_le_card
  intro S hS
  obtain ⟨hg,h'⟩ := mem_sdiff.mp hS
  obtain ⟨hs,hg⟩ := (is_good ht).mp hg
  have hts : t ∈ S := by
    by_contra hh
    have hR : S ⊆ R := fun j hj => mem_erase.mpr ⟨by grind,mem_univ _⟩
    have e : S ∈ base t O := by rw [hu];exact mem_powersetCard.mpr ⟨hR,hs⟩
    exact h' (mem_filter.mp e).1
  obtain ⟨i,hi,hit,hb'⟩ := hg hts
  let T : Face n := {t,i}
  have hT : T ⊆ S := insert_subset_iff.mpr ⟨hts,singleton_subset_iff.mpr hi⟩
  have hT' : T ∈ good t B 2 := (is_edge ht hit.symm).mpr ⟨fun _ => hb',fun _ => ht⟩
  have hU : S \ T ∈ absent t F a := by
    apply mem_sdiff.mpr
    constructor
    · apply mem_powersetCard.mpr
      have h2 := ((is_good ht).mp hT').1
      exact ⟨fun x hx => mem_erase.mpr ⟨by rintro rfl;exact (mem_sdiff.mp hx).2 (mem_insert_self ..),
        mem_univ _⟩,by rw [card_sdiff_of_subset hT,hs,h2];omega⟩
    intro hm
    exact h' (by simpa only [sdiff_union_of_subset hT] using hc _ (mem_filter.mp hm).1 _ hT' disjoint_sdiff_self_left)
  exact mem_image.mpr ⟨(i,S \ T),mem_product.mpr
    ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hit,mem_univ _⟩,hb'⟩,hU⟩,union_sdiff_of_subset hT⟩

end Star

end PermAllN.Wave93B

