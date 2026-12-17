module
public import PermAllN.Wave93B.Shapes

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

open UV
variable {H : Finset (Face n)} {u v x yy z : Fin n}
def StarAt (H : Finset (Face n)) (z : Fin n) : Prop :=
  ∀ x yy, x ≠ yy → x ≠ z → yy ≠ z → ({x,yy} : Face n) ∈ H
def NonStar (H : Finset (Face n)) := ∀ z, ¬StarAt H z

theorem sh_old {S : Face n} (hs : S ∈ sh u v H) (hx : u ∉ S ∨ v ∈ S) : S ∈ H := by
  rcases sh_cases hs with h|h
  · exact h.1
  tauto

theorem sh_two (_he : u ≠ v) (hx : x ≠ u) (_hy : x ≠ v)
    (h : ({u,x} : Face n) ∈ sh u v H) : ({u,x} : Face n) ∈ H ∨ ({v,x} : Face n) ∈ H := by
  rcases sh_cases h with h|h
  · exact .inl h.1
  right
  simpa [hx.symm] using h.2.2

theorem sh_both (he : u ≠ v) (hx : x ≠ u) (hy : x ≠ v)
    (h : ({v,x} : Face n) ∈ sh u v H) : ({v,x} : Face n) ∈ H ∧ ({u,x} : Face n) ∈ H := by
  rcases sh_cases h with h|h
  · exact ⟨h.1,by simpa [hy.symm] using h.2 (by simp [he,hx.symm]) (by simp)⟩
  simp [he,hx.symm] at h

theorem sh_center (hs : NonStar H) (hne : u ≠ v) (ha : StarAt (sh u v H) z) : z=v := by
  by_contra hz
  apply hs z
  intro a b hab haz hbz
  have aux (huz : u ≠ z) (x : Fin n) (hx : x ≠ u) (hy : x ≠ z) : ({u,x} : Face n) ∈ H := by
    by_cases h : x=v
    · subst x
      exact sh_old (ha u v hne (by grind) (Ne.symm hz)) (.inr (by simp))
    exact (sh_both hne hx h (ha _ _ (Ne.symm h) (Ne.symm hz) hy)).2
  by_cases h : a=u
  · subst a;exact aux haz b hab.symm hbz
  by_cases h' : b=u
  · subst b;rw [pair_comm];exact aux hbz a h haz
  exact sh_old (ha a b hab haz hbz) (.inl (by simp [(Ne.symm h),(Ne.symm h')]))

theorem two_witness (hs : NonStar H) (hne : u ≠ v) (ha : StarAt (sh u v H) v) :
    ∃ x, x ≠ u ∧ x ≠ v ∧ ({u,x} : Face n) ∉ H ∧ ({v,x} : Face n) ∈ H := by
  by_contra! hn
  apply hs v
  intro a b hab hav hbv
  have aux (x : Fin n) (hx : x ≠ u) (hy : x ≠ v) : ({u,x} : Face n) ∈ H := by
    have := sh_two hne hx hy (ha _ _ hx.symm hne hy)
    by_contra h
    exact hn _ hx hy h (this.resolve_left h)
  by_cases h : a=u
  · subst a;exact aux b hab.symm hbv
  by_cases h' : b=u
  · subst b;rw [pair_comm];exact aux a h hav
  exact sh_old (ha a b hab hav hbv) (.inl (by simp [(Ne.symm h),(Ne.symm h')]))

theorem split_cover (hs : NonStar H) (hne : u ≠ v) (ha : StarAt (sh u v H) v) :
    ∃ x yy, x ≠ u ∧ x ≠ v ∧ yy ≠ u ∧ yy ≠ v ∧ x ≠ yy ∧
      ({u,x} : Face n) ∉ H ∧ ({v,x} : Face n) ∈ H ∧
      ({v,yy} : Face n) ∉ H ∧ ({u,yy} : Face n) ∈ H := by
  obtain ⟨x,hx,hx',ha',hb⟩ := two_witness hs hne ha
  have h := hs u
  unfold StarAt at h
  push Not at h
  obtain ⟨a,b,hab,hau,hbu,h⟩ := h
  have aux (yy : Fin n) (hy : yy ≠ u) (hy' : yy ≠ v) (hm : ({v,yy} : Face n) ∉ H) :
      ({u,yy} : Face n) ∈ H := (sh_two hne hy hy' (ha _ _ hy.symm hne hy')).resolve_right hm
  by_cases hv : a=v
  · subst a
    exact ⟨x,b,hx,hx',hbu,hab.symm,by grind,ha',hb,h,aux _ hbu hab.symm h⟩
  by_cases hv' : b=v
  · subst b
    rw [pair_comm] at h
    exact ⟨x,a,hx,hx',hau,hab,by grind,ha',hb,h,aux _ hau hab h⟩
  exact (h (sh_old (ha _ _ hab hv hv') (.inl (by simp [hau.symm,hbu.symm])))).elim

theorem covered {S : Face n} (ha : StarAt (sh u v H) v) (hc : S.card=2) (hs : S ∉ H) :
    u ∈ S ∨ v ∈ S := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  by_contra! h
  apply hs
  exact sh_old (ha a b hab (by simp at h;grind) (by simp at h;grind)) (.inl h.1)

theorem other_shift {x yy : Fin n} (hs : NonStar H) (ha : StarAt (sh u v H) v)
    (hc : 4 < (levels n 2 \ H).card)
    (xh : x ≠ u) (xv : x ≠ v) (yh : yy ≠ u) (yv : yy ≠ v) (hne : x ≠ yy) :
    NonStar (sh x yy H) := by
  intro z hz
  have eq : z=yy := sh_center hs hne hz
  subst z
  have he : levels n 2 \ H ⊆ ({{u,x},{u,yy},{v,x},{v,yy}} : Finset (Face n)) := by
    intro S hS
    obtain ⟨h,h'⟩ := mem_sdiff.mp hS
    have ht := (mem_powersetCard.mp h).2
    have h₁ := covered ha ht h'
    have h₂ := covered hz ht h'
    have aux (a b) (hab : b ≠ a) (hu : a ∈ S) (hx : b ∈ S) : S = {a,b} := by
      symm
      exact eq_of_subset_of_card_le (by simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨hu,hx⟩) (by simp [ht,hab.symm])
    simp only [mem_insert,mem_singleton]
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · exact .inl (aux _ _ xh h₁ h₂)
    · exact .inr (.inl (aux _ _ yh h₁ h₂))
    · exact .inr (.inr (.inl (aux _ _ xv h₁ h₂)))
    exact .inr (.inr (.inr (aux _ _ yv h₁ h₂)))
  have e := card_le_card he
  have h₁ := card_insert_le ({u,x} : Face n) ({{u,yy},{v,x},{v,yy}} : Finset (Face n))
  have h₂ := card_insert_le ({u,yy} : Face n) ({{v,x},{v,yy}} : Finset (Face n))
  have h₃ := card_insert_le ({v,x} : Face n) ({{v,yy}} : Finset (Face n))
  rw [card_singleton] at h₃
  omega

theorem stable_nonstar (hs : NonStar H) (hc : 4 < (levels n 2 \ H).card)
    (maximal : ∀ u v, NonStar (sh u v H) → score (sh u v H) ≤ score H) : Up H := by
  intro S hS u v hv hu he
  by_contra hn
  have e := improves hv hS hu he hn
  have hh : ¬NonStar (sh u v H) := fun h => e.not_ge (maximal u v h)
  unfold NonStar at hh
  push Not at hh
  obtain ⟨z,hz⟩ := hh
  obtain rfl : z=v := sh_center hs hv.ne' hz
  obtain ⟨x,yy,xh,xv,yh,yv,hne,ha,hb,hd,hf⟩ := split_cover hs hv.ne' hz
  rcases lt_or_gt_of_ne hne with h|h
  · have hl := maximal yy x (other_shift hs hz hc yh yv xh xv h.ne')
    apply (improves h hb (by simp [yv,h.ne']) (by simp) ?_).not_ge hl
    simpa [xv,pair_comm] using hd
  have hl := maximal x yy (other_shift hs hz hc xh xv yh yv h.ne')
  apply (improves h hf (by simp [xh,h.ne']) (by simp) ?_).not_ge hl
  simpa [yh,pair_comm] using ha

end PermAllN.Wave93B

