module

public import PermExit1.F4Complete

set_option maxHeartbeats 460000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

theorem prescribed [Fintype ι] (D E : Finset ι) (sub : E ⊆ D) (i : ι)
    (hi : i ∈ D) (ne : i ∉ E) :
    ∃ (π : Fin D.card ≃ ↥D) (t : Fin D.card), (π t).val = i ∧ prior π t = E := by
  classical
  let w := fun j => if j ∈ E then 0 else if j = i then 1 else (2 : ℕ)
  let f := fun j => toLex (w j,Fintype.equivFin ι j)
  let : LinearOrder ι := LinearOrder.lift' f (by
    intro a b h
    exact (Fintype.equivFin ι).injective (congrArg (fun x => (ofLex x).2) h))
  let e := D.orderIsoOfFin rfl
  let t := e.symm ⟨i,hi⟩
  have ht : (e t).val = i := by simp [t]
  refine ⟨e.toEquiv,t,ht,?_⟩
  have he (j : ι) : j < i ↔ j ∈ E := by
    change f j < f i ↔ _
    by_cases hj : j = i
    · simp [hj,ne]
    by_cases hjE : j ∈ E <;> simp [f,w,Prod.Lex.toLex_lt_toLex,hj,ne,hjE]
  ext j
  simp only [prior,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,rfl⟩
    apply (he _).mp
    exact ht ▸ (show (e a).val < (e t).val from e.strictMono ha)
  · intro hj
    let a := e.symm ⟨j,sub hj⟩
    have ha : (e a).val = j := by simp [a]
    refine ⟨a, e.lt_iff_lt.mp ?_,ha⟩
    change (e a).val < (e t).val
    rw [ha,ht,he];exact hj

variable [Fintype ι] [CharZero K] {L : ι → Parent K n} {n3 : 3 ≤ n} {D : Finset ι}

theorem subset_step (f3 : DoubleShadow n) (full : Full L n3 D)
    (first : First L n3 D 1 (by omega)) (E : Finset ι) (sub : E ⊆ D)
    (i : ι) (hi : i ∈ D) (ne : i ∉ E) :
    let v := vInc L (by omega) E i 1 (by omega)
    (v = 0 ∨ v = n) ∧ n * bInc L (by omega) E i 3 n3 = n.choose 3 * v := by
  obtain ⟨π,t,ht,he⟩ := prescribed D E sub i hi ne
  have hh := first π t
  have dich := (strictArrow f3 L n3 D full 1 n3 π t).2 hh.symm
  rw [he,ht,Nat.choose_one_right] at hh dich
  exact ⟨dich,hh⟩

theorem normalized (f3 : DoubleShadow n) (full : Full L n3 D)
    (first : First L n3 D 1 (by omega)) (E : Finset ι) (sub : E ⊆ D) :
    n * kRank L (by omega) E 3 n3 = n.choose 3 * zRank L (by omega) E 1 (by omega) := by
  classical
  have hn : 2 ≤ n := by omega
  induction E using Finset.induction_on with
  | empty =>
    have hz (j) (hj : j ≤ n) : zRank L hn ∅ j hj = 0 := by
      rw [zRank,rk,Submodule.finrank_eq_zero,range_eq_bot,← ker_eq_top]
      exact empty_readings _ _ _
    have hk := (balanceRanks L hn ∅ 3 n3).1
    rw [hz] at hk
    rw [hz,show kRank L hn ∅ 3 _ = 0 by omega,mul_zero,mul_zero]
  | @insert i E hi ih =>
    obtain ⟨hiD,he⟩ := insert_subset_iff.mp sub
    have h := (subset_step f3 full first E he i hiD hi).2
    have e₁ : zRank L hn (insert i E) 1 (by omega) = zRank L hn E 1 (by omega) +
        vInc L hn E i 1 (by omega) := (increment (ordinary L hn) E i 1 (by omega)).1
    have e₂ : kRank L hn (insert i E) 3 n3 = kRank L hn E 3 n3 +
        bInc L hn E i 3 n3 := (increment (ordinary L hn) E i 3 n3).2.1
    rw [e₁,e₂,mul_add,mul_add,ih he,h]

omit [Fintype ι] in
theorem span_z (sp : Span L n3 D) : zRank L (by omega) D 1 (by omega) = n*n := by
  have hn : 2 ≤ n := by omega
  have he := (polarIdentification L D 1 (by omega)).1
  rw [show (⨆ i ∈ D, range (polarMap (term (L i)) 1 (by omega))) = ⊤ from sp,
    Submodule.map_top,LinearEquiv.range] at he
  have hi : IF L D 1 (by omega) = ⊥ := by
    apply Subspace.dualAnnihilator_inj.mp
    rw [← he,Submodule.dualAnnihilator_bot]
  have h := z_add L hn D 1 (by omega)
  rw [hi,finrank_bot,add_zero] at h
  rw [h]
  change finrank K (Hom K n 1) = _
  rw [← (linear K n).finrank_eq,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin]

section
omit [Fintype ι] [CharZero K]
def BasisBlocks (L : ι → Parent K n) (n3 : 3 ≤ n) (B : Finset ι) :=
  Function.Bijective (readings (ordinary L (le_trans (by decide : 2 ≤ 3) n3)) B 1 (le_trans (by decide : 1 ≤ 3) n3))
end

omit [Fintype ι] [CharZero K] in
theorem tuple_dim {E : Finset ι} (h : Full L n3 E) (j : ℕ) (hj : j ≤ n) :
    finrank K (readingSpace L E j hj) = E.card * n.choose j := by
  change finrank K (∀ i : E, Qi (L i) j hj) = _
  have hf : ∀ i : E, Module.Free K (Qi (L i) j hj) := fun i => by unfold Qi;infer_instance
  rw [Module.finrank_pi_fintype]
  have he (i : E) : finrank K (Qi (L i) j hj) = n.choose j :=
    full_rank (h i i.property).1 _ _
  simp only [he,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id]

theorem extract_blocks (f3 : DoubleShadow n) (full : Full L n3 D)
    (first : First L n3 D 1 (by omega)) (sp : Span L n3 D) :
    ∃ B ⊆ D, B.card = n ∧ BasisBlocks L n3 B ∧
      IF L B 1 (by omega) = IF L D 1 (by omega) ∧
      IP K n 3 n3 ⊓ IF L B 3 n3 = IP K n 3 n3 ⊓ IF L D 3 n3 := by
  classical
  have hn : 2 ≤ n := by omega
  have h1 : 1 ≤ n := by omega
  let F := D.powerset.filter fun E => zRank L hn E 1 h1 = E.card*n
  have hne : F.Nonempty := by
    have h := z_add L hn ∅ 1 h1
    have hh : IF L ∅ 1 h1 = ⊤ := by
      exact top_unique fun a _ => (mem_IF _ _ _ _ a).mpr (by simp)
    rw [hh,finrank_top] at h
    have h : zRank L hn ∅ 1 h1 = 0 := by omega
    exact ⟨∅,by simp [F,h]⟩
  obtain ⟨B,hB,hm⟩ := exists_max_image F Finset.card hne
  obtain ⟨hs,hz⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp hs
  have he : IF L B 1 h1 = IF L D 1 h1 := by
    apply le_antisymm _ (if_anti L B 1 h1 sub)
    intro a ha
    rw [mem_IF]
    intro i hi
    by_cases hb : i ∈ B
    · exact (mem_IF L B _ _ a).mp ha i hb
    have h := (increment (ordinary L hn) B i 1 h1).1
    change zRank L hn (insert i B) 1 h1 = zRank L hn B 1 h1 + vInc L hn B i 1 h1 at h
    rcases (subset_step f3 full first B sub i hi hb).1 with hv|hv
    · have hh := z_add L hn (insert i B) 1 h1
      have hk := z_add L hn B 1 h1
      have eq := Submodule.eq_of_le_of_finrank_le (if_anti L B 1 h1 (subset_insert i B))
        (by omega)
      exact (mem_IF L _ _ _ a).mp (eq.symm ▸ ha : a ∈ IF L (insert i B) 1 h1) i (mem_insert_self _ _)
    · have hh := hm (insert i B) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hi,sub⟩),
        by rw [h,hv,hz,card_insert_of_notMem hb,add_mul,one_mul]⟩)
      rw [card_insert_of_notMem hb] at hh
      omega
  have hD := z_add L hn D 1 h1
  have hB' := z_add L hn B 1 h1
  rw [he] at hB'
  have eq := Nat.add_right_cancel (hB'.trans hD.symm)
  have hc : B.card = n := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n)
    (hz.symm.trans (eq.trans (span_z sp)))
  refine ⟨B,sub,hc,?_,he,?_⟩
  · let f := readings (ordinary L hn) B 1 h1
    have hd : finrank K (readingSpace L B 1 h1) = zRank L hn B 1 h1 := by
      rw [tuple_dim (n3 := n3) (fun i hi => full i (sub hi)),Nat.choose_one_right,hz]
    have : FiniteDimensional K (readingSpace L B 1 h1) := by
      unfold readingSpace tupleSpace
      exact Module.Finite.pi (R := K) (M := fun i : B => Qi (L i) 1 h1)
    have hu : Function.Surjective f := range_eq_top.mp (Submodule.eq_top_of_finrank_eq hd.symm)
    have hv : finrank K (Op K n 1) = finrank K (readingSpace L B 1 h1) := by
      rw [hd,eq,span_z sp]
      change finrank K (Hom K n 1) = _
      rw [← (linear K n).finrank_eq,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin]
    exact ⟨(injective_iff_surjective_of_finrank_eq_finrank hv).mpr hu,hu⟩
  · have e := normalized f3 full first B sub
    rw [eq,← normalized f3 full first D (Subset.rfl)] at e
    have hh := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) e
    have h₁ := k_add L hn D 3 n3
    have h₂ := k_add L hn B 3 n3
    exact (Submodule.eq_of_le_of_finrank_le
      (inf_le_inf_left (IP K n 3 n3) (if_anti L B 3 n3 sub)) (by omega)).symm

end PermExit1.F4_0
