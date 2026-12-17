module
public import PermAllN.Wave93.MatchingCount

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable {V : Face n} {F H D O : Finset (Face n)} {j : ℕ}

theorem critical_fiber (h : Matching V H D) (hv : V.card = 2*j+2)
    (hf : ∀ S ∈ F, S.card = j) (hc : Covers F H O) (p : ℕ) :
    ((inside F V).filter (fun S => (inside D S).card = p)).card ≤
      ((inside O V).filter (fun Z => (inside D Z).card - 1 = p)).card := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p)
  apply card_mul_le_card_mul (fun S Z => S ⊆ Z ∧ Z \ S ∈ D)
  · intro S hs
    obtain ⟨hs,he⟩ := mem_filter.mp hs
    obtain ⟨hs,hsv⟩ := mem_filter.mp hs
    have ht := matching_card h
    have hx := hits_compl h hsv
    have hh := hf S hs
    have hn : p.succ = (inside D (V \ S)).card := by omega
    rw [hn]
    apply card_le_card_of_injOn (fun e => S ∪ e)
    · intro e hm
      obtain ⟨he',hsub⟩ := mem_filter.mp hm
      have hd : Disjoint S e :=
        disjoint_left.mpr fun _ hi hh => (mem_sdiff.mp (hsub hh)).2 hi
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hc S hs e (h.1 he') hd,
        union_subset hsv (hsub.trans sdiff_subset)⟩,?_⟩,
        subset_union_left,by rw [union_sdiff_cancel_left hd]; exact he'⟩
      rw [hits_add h he' hd]; omega
    intro a ha b hb eq
    have d {e} (he : e ∈ inside D (V \ S)) : Disjoint S e :=
      disjoint_left.mpr fun _ hi hh => (mem_sdiff.mp ((mem_filter.mp he).2 hh)).2 hi
    exact (union_sdiff_cancel_left (d ha)).symm.trans
      ((congrArg (fun z => z \ S) eq).trans (union_sdiff_cancel_left (d hb)))
  · intro Z hz
    have a := (mem_filter.mp hz).2
    apply le_trans _ (show (inside D Z).card ≤ p+1 by omega)
    apply card_le_card_of_injOn (fun S => Z \ S)
    · intro S hs
      exact mem_filter.mpr ⟨(mem_filter.mp hs).2.2,sdiff_subset⟩
    intro S hs R hr eq
    have hx := (mem_filter.mp hs).2.1
    have hy := (mem_filter.mp hr).2.1
    have he := congrArg (fun x => Z \ x) eq
    simpa only [Finset.sdiff_sdiff_eq_self hx,Finset.sdiff_sdiff_eq_self hy] using he

theorem critical (h : Matching V H D) (hv : V.card = 2*j+2)
    (hf : ∀ S ∈ F, S.card = j) (hc : Covers F H O) :
    (inside F V).card ≤ (inside O V).card := by
  have hb (S : Face n) : (inside D S).card ≤ D.card := card_filter_le _ _
  let R := Finset.range (D.card+1)
  rw [card_eq_sum_card_fiberwise (f := fun S => (inside D S).card)
      (s := inside F V) (t := R) (fun s _ => mem_range.mpr (Nat.lt_succ_of_le (hb s))),
    card_eq_sum_card_fiberwise (f := fun S => (inside D S).card-1)
      (s := inside O V) (t := R) (fun s _ => mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (hb s))))]
  exact sum_le_sum fun p _ => critical_fiber h hv hf hc p

theorem contain_count {l : ℕ} (hl : j ≤ l) {S : Face n} (hs : S.card = j) :
    ((levels n l).filter (fun V => S ⊆ V)).card = (n-j).choose (l-j) := by
  have he : (Sᶜ.powersetCard (l-j)).card = (n-j).choose (l-j) := by
    simp [card_compl,hs]
  rw [← he]
  apply card_bij' (fun V _ => V \ S) (fun T _ => S ∪ T)
  · intro V h
    obtain ⟨hv,hsv⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2,by
      rw [card_sdiff_of_subset hsv,hs,(mem_powersetCard.mp hv).2]⟩
  · intro T h
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp h
    have hd : Disjoint S T := disjoint_left.mpr fun _ ha hb => (mem_compl.mp (ht hb)) ha
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_union_of_disjoint hd]; omega⟩,subset_union_left⟩
  · exact fun V h => union_sdiff_of_subset (mem_filter.mp h).2
  · intro T h
    exact union_sdiff_cancel_left (disjoint_left.mpr fun _ ha hb =>
      (mem_compl.mp ((mem_powersetCard.mp h).1 hb)) ha)

theorem inside_sum (F : Finset (Face n)) (hf : ∀ S ∈ F, S.card = j) (l : ℕ) (hl : j ≤ l) :
    ∑ V ∈ levels n l, (inside F V).card = F.card * (n-j).choose (l-j) := by
  have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := F) (t := levels n l) (fun S V => S ⊆ V)
  refine e.symm.trans ?_
  unfold bipartiteAbove
  rw [sum_congr rfl (fun S hs => contain_count hl (hf S hs)),sum_const,smul_eq_mul]

theorem match_shadow (hj : 2*j+2 ≤ n)
    (hf : ∀ S ∈ F, S.card = j) (ho : ∀ Z ∈ O, Z.card = j+2)
    (hc : Covers F H O) (hh : (levels n 2 \ H).card ≤ 2*j) :
    F.card * n.choose (j+2) ≤ O.card * n.choose j := by
  let l := 2*j+2
  have hl : j+2 ≤ l := by unfold l; omega
  have he : ∑ V ∈ levels n l, (inside F V).card ≤ ∑ V ∈ levels n l, (inside O V).card := by
    apply sum_le_sum
    intro V hv
    have hx : V.powersetCard 2 \ H ⊆ levels n 2 \ H := by
      intro e hm
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hm
      exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h₁).2⟩,h₂⟩
    obtain ⟨D,hd⟩ := matching_exists V H (mem_powersetCard.mp hv).2 ((card_le_card hx).trans hh)
    exact critical hd (mem_powersetCard.mp hv).2 hf hc
  rw [inside_sum F hf l (by omega),inside_sum O ho l hl] at he
  have eq := Nat.choose_mul (n := n) (show j ≤ l by omega)
  have eq' := Nat.choose_mul (n := n) hl
  rw [show l.choose j = l.choose (j+2) by
    rw [← Nat.choose_symm (show j ≤ l by omega),show l-j=j+2 by unfold l; omega]] at eq
  have ep : 0 < n.choose j * (n-j).choose (l-j) :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by unfold l; omega))
  apply Nat.le_of_mul_le_mul_right _ ep
  calc
    _ = F.card * (n-j).choose (l-j) * n.choose (j+2) * n.choose j := by ring
    _ ≤ O.card * (n-(j+2)).choose (l-(j+2)) * n.choose (j+2) * n.choose j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)
    _ = _ := by rw [eq.symm,eq']; ring

end PermAllN.Wave93
