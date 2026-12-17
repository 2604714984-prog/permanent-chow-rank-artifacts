module
public import PermAllN.Wave93.MatchingCount

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable {F H O : Finset (Face n)} {j : ℕ}

def Mixed (F : Finset (Face n)) (j : ℕ) (V : Face n) :=
  ∃ S ∈ F, S ⊆ V ∧ ∃ R : Face n, R ⊆ V ∧ R.card = j ∧ R ∉ F

theorem seam {V : Face n} (hf : ∀ S ∈ F, S.card = j) (hm : Mixed F j V) :
    ∃ S ∈ F, ∃ z ∈ V, z ∉ S ∧ S ⊆ V ∧ Mixed F j (insert z S) := by
  classical
  obtain ⟨S,hS,hv,R,hr,hrc,hrf⟩ := hm
  obtain ⟨A,ha,hmax⟩ := exists_max_image (inside F V) (fun x => (x ∩ R).card)
    ⟨S,mem_filter.mpr ⟨hS,hv⟩⟩
  obtain ⟨haf,hav⟩ := mem_filter.mp ha
  have eq := (hf A haf).trans hrc.symm
  have he : A ≠ R := fun e => hrf (e ▸ haf)
  obtain ⟨x,hx,hxr⟩ := not_subset.mp (fun h : A ⊆ R => he (eq_of_subset_of_card_le h eq.ge))
  obtain ⟨z,hzr,hz⟩ := not_subset.mp (fun h : R ⊆ A => he (eq_of_subset_of_card_le h eq.le).symm)
  let B := insert z (A.erase x)
  have hb : B ⊆ insert z A := insert_subset_insert z (erase_subset _ _)
  have hc : B.card = j := by
    unfold B
    rw [card_insert_of_notMem (fun h => hz (mem_of_mem_erase h)),
      card_erase_add_one hx,hf A haf]
  refine ⟨A,haf,z,hr hzr,hz,hav,A,haf,subset_insert _ _,B,hb,hc,?_⟩
  intro hbf
  have hl := hmax B (mem_filter.mpr ⟨hbf,hb.trans (insert_subset (hr hzr) hav)⟩)
  apply (not_lt_of_ge hl)
  apply card_lt_card
  refine ⟨fun i hi => ?_,fun h => hz (mem_inter.mp (h (mem_inter.mpr
    ⟨mem_insert_self _ _,hzr⟩))).1⟩
  obtain ⟨hi,hj⟩ := mem_inter.mp hi
  exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr
    ⟨fun e => hxr (e ▸ hj),hi⟩),hj⟩

def holes (H : Finset (Face n)) := (levels n 2 \ H).biUnion (fun x => x)

theorem holes_bound (H : Finset (Face n)) :
    (holes H).card ≤ (levels n 2 \ H).card * 2 := by
  unfold holes
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun e he => (mem_powersetCard.mp (mem_sdiff.mp he).1).2.le

theorem clear_edge {x z : Fin n} (hx : x ∉ holes H) (hz : x ≠ z) :
    ({x,z} : Face n) ∈ H := by
  by_contra hh
  exact hx (mem_biUnion.mpr ⟨{x,z},mem_sdiff.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,by simp [hz]⟩,hh⟩,by simp⟩)

def mixedSet (F O : Finset (Face n)) (j : ℕ) : Finset (Face n) := by
  classical
  exact O.filter (Mixed F j)

theorem mixed_iff {Z : Face n} :
    Z ∈ mixedSet F O j ↔ Z ∈ O ∧ Mixed F j Z := by
  classical
  exact mem_filter

theorem extend_seam (hf : ∀ S ∈ F, S.card = j) (hc : Covers F H O)
    {V : Face n} (hm : Mixed F j V) :
    ∃ U : Face n, U ⊆ V ∧ U.card = j+1 ∧ Mixed F j U ∧
      ∀ x ∈ (V ∪ holes H)ᶜ, insert x U ∈ mixedSet F O j := by
  obtain ⟨S,hS,z,hz,hzs,hsv,h⟩ := seam hf hm
  have hu := insert_subset hz hsv
  refine ⟨insert z S,hu,by rw [card_insert_of_notMem hzs,hf S hS],h,?_⟩
  intro x hx
  have hxv : x ∉ V := fun a => mem_compl.mp hx (mem_union_left _ a)
  have hxh : x ∉ holes H := fun a => mem_compl.mp hx (mem_union_right _ a)
  have hd : Disjoint S ({x,z} : Face n) := by
    rw [disjoint_left]
    intro i hi
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact hxv (hsv hi)
    exact hzs hi
  have ho := hc S hS _ (clear_edge hxh (fun e => hxv (e.symm ▸ hz))) hd
  apply mixed_iff.mpr
  constructor
  · rwa [union_comm,insert_union,singleton_union] at ho
  obtain ⟨A,hA,ha,R,hr,he,hn⟩ := h
  exact ⟨A,hA,ha.trans (subset_insert _ _),R,hr.trans (subset_insert _ _),he,hn⟩

end PermAllN.Wave93
