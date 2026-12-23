import PermExit1.MergeTri

/-! The exact quotient in Lemma 73. The triangular estimate in the
library needs only the resulting upper bound. All maps below are the
maps of the supplied ordered projection, with no independence assumption. -/
noncomputable section
namespace Paper1.Ordered
open Finset Module LinearMap PermExit1 PermExit1.F3 Perm86.Merge
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1800
universe u v
variable {K : Type u} [Field K] {n p : ℕ} {ι : Type v}
    {L : ι → Parent K n} {n2 : 2 ≤ n}
    {he : 1 ≤ p+2 ∧ p+2 < n} {a : EvalFamily L n2}
    (B : HighData L n2 p (p+2) rfl he a) (wf : WitnessFamily B)

def nullInputs := ((ker (response B)).map B.E).comap B.ν

def witnesses : Submodule K B.U :=
  Submodule.span K {u | ∃ (i : B.high) (v : wf.U i),
    u = insertAt L B.high p (by omega) i v.val}

theorem target_split : Sdagger B wf =
    (ker B.E).map (response B) ⊔ (witnesses B wf).map ((response B).comp B.Hlift) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_,hx,rfl⟩
    rcases hx with ⟨z,rfl⟩ | ⟨i,v,rfl⟩
    · exact Submodule.mem_sup_left ⟨z.val,z.property,rfl⟩
    · exact Submodule.mem_sup_right ⟨_,Submodule.subset_span ⟨i,v,rfl⟩,rfl⟩
  refine sup_le ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact Submodule.subset_span ⟨_,Or.inl ⟨⟨x,hx⟩,rfl⟩,rfl⟩
  · rw [witnesses,Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_,⟨i,v,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨_,Or.inr ⟨i,v,rfl⟩,rfl⟩

theorem kernel_identity : ker (discard B wf) =
    (nullInputs B ⊔ ker B.π) ⊔ witnesses B wf := by
  apply le_antisymm
  · intro u hu
    change (Sdagger B wf).mkQ (response B (B.Hlift u)) = 0 at hu
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,target_split] at hu
    obtain ⟨_,⟨x,hx,rfl⟩,_,⟨w,hw,rfl⟩,e⟩ := Submodule.mem_sup.mp hu
    have h : B.π (u-w) ∈ nullInputs B := by
      refine ⟨B.Hlift (u-w)-x,?_,?_⟩
      · change B.Hlift (u-w)-x ∈ ker (response B)
        rw [mem_ker,map_sub,map_sub,map_sub,sub_eq_zero]
        exact sub_eq_iff_eq_add.mpr e.symm
      · rw [map_sub,mem_ker.mp hx,sub_zero]
        exact LinearMap.congr_fun B.sec _
    refine Submodule.mem_sup.mpr ⟨u-w,?_,w,hw,sub_add_cancel _ _⟩
    refine Submodule.mem_sup.mpr ⟨_,h,u-w-B.π (u-w),?_,add_sub_cancel _ _⟩
    rw [mem_ker,map_sub,← LinearMap.comp_apply,B.idem,sub_self]
  refine sup_le (sup_le ?_ ?_) ?_
  · rintro u ⟨x,hx,h⟩
    rw [mem_ker,sameResponse B wf x u h.symm,mem_ker.mp hx,map_zero]
  · intro u hu
    have e : B.Hlift u ∈ ker B.E := by
      rw [mem_ker,← LinearMap.comp_apply,B.sec,LinearMap.comp_apply,mem_ker.mp hu,map_zero]
    change (Sdagger B wf).mkQ (response B (B.Hlift u)) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,target_split]
    exact Submodule.mem_sup_left ⟨_,e,rfl⟩
  · intro u hu
    change (Sdagger B wf).mkQ (response B (B.Hlift u)) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,target_split]
    exact Submodule.mem_sup_right ⟨u,hu,rfl⟩

theorem exact_quotient [Fintype ι] : rk (response B) = finrank K (Sdagger B wf) +
    finrank K (B.U ⧸ ((nullInputs B ⊔ ker B.π) ⊔ witnesses B wf)) := by
  rw [← kernel_identity,(discard B wf).quotKerEquivRange.finrank_eq]
  refine le_antisymm (rankDiscard B wf) ?_
  have incl : Sdagger B wf ≤ range (response B) := by
    rw [target_split]
    refine sup_le ?_ ?_
    · rintro _ ⟨x,_,rfl⟩
      exact ⟨x,rfl⟩
    · rintro _ ⟨u,_,rfl⟩
      exact ⟨B.Hlift u,rfl⟩
  have rr : range (discard B wf) ≤ (range (response B)).map (Sdagger B wf).mkQ := by
    rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨B.Hlift u,rfl⟩,rfl⟩
  have h := restrict_rank_add (Sdagger B wf).mkQ (range (response B))
  rw [rk,range_domRestrict,Submodule.ker_mkQ,inf_eq_right.mpr incl,add_comm] at h
  exact (Nat.add_le_add_left (Submodule.finrank_mono rr) _).trans_eq h

end Paper1.Ordered
