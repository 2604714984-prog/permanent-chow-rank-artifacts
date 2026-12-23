import PBlocksBasis

/-! The two full input spaces at j and j+2 have different kernels.
Both restrictions onto the same maximal blocks are surjective. -/
noncomputable section
namespace Paper1.Blocks
open PermExit1 PermExit1.F4_0 Module LinearMap Finset
open scoped Classical

set_option maxHeartbeats 1800000
universe u v
variable {K : Type u} [Field K] [CharZero K] {ι : Type v} [Fintype ι] {n j : ℕ}
variable {L : ι → Parent K n} {B E : Finset ι} {n3 : 3 ≤ n} {step : j+2 ≤ n}

theorem advance (full : Full L n3 E) (first : First L n3 E j step)
    (sub : B ⊆ E) {i : ι} (hi : i ∈ E) (out : i ∉ B) :
    let v := vInc L (by omega) B i j (by omega)
    (v = 0 ∨ v = n.choose j) ∧
    n.choose j * bInc L (by omega) B i (j+2) step = n.choose (j+2) * v := by
  have ds : DoubleShadow n := fun _ h => F3.doubleShadow h
  obtain ⟨π,t,ht,he⟩ := prescribed E B sub i hi out
  have eq := first π t
  have dich := (strictArrow ds L n3 E full j step π t).2 eq.symm
  rw [he,ht] at eq dich
  exact ⟨dich,eq⟩

theorem scaled (full : Full L n3 E) (first : First L n3 E j step)
    (sub : B ⊆ E) :
    n.choose j * kRank L (by omega) B (j+2) step =
      n.choose (j+2) * zRank L (by omega) B j (by omega) := by
  apply first_total L B j n3 step
  intro π t
  have h : prior π t ⊆ E := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact sub (π k).property
  have ne : (π t).val ∉ prior π t := by
    intro ht
    obtain ⟨k,hk,e⟩ := mem_image.mp ht
    have et := π.injective (Subtype.ext e)
    exact (ne_of_lt (mem_filter.mp hk).2) et
  exact (advance full first h (sub (π t).property) ne).2

omit [Fintype ι] [CharZero K] in
private theorem readingFinite (L : ι → Parent K n) (B : Finset ι) (hj : j ≤ n) :
    FiniteDimensional K (readingSpace L B j hj) := by
  unfold readingSpace tupleSpace
  exact Module.Finite.pi (R := K) (M := fun b : B => Qi (L b) j hj)

omit [Fintype ι] in
theorem direct_rank (full : Full L n3 E) (sub : B ⊆ E) (j : ℕ) (hj : j ≤ n) :
    Direct L B hj ↔ zRank L (le_trans (by decide : 2 ≤ 3) n3) B j hj = B.card * n.choose j := by
  let f := readings (ordinary L (le_trans (by decide : 2 ≤ 3) n3)) B j hj
  let : FiniteDimensional K (readingSpace L B j hj) := readingFinite L B hj
  have h := tuple_dim (L:=L) (E:=B) (n3 := n3) (fun i hi => full i (sub hi)) j hj
  rw [direct_iff,← h]
  change Function.Surjective f ↔ finrank K (range f) = _
  rw [← range_eq_top]
  constructor
  · intro he
    rw [he,finrank_top]
  · exact fun h => Submodule.eq_top_of_finrank_eq h

theorem lower_kernel (full : Full L n3 E) (first : First L n3 E j step)
    (basis : MaximalBlocks L B (show j ≤ n by omega) E) :
    IF L B j (by omega) = IF L E j (by omega) := by
  have n2 : 2 ≤ n := by omega
  have hj : j ≤ n := by omega
  have hd := (direct_rank full basis.sub j hj).mp basis.direct
  apply le_antisymm _ (if_anti L B j hj basis.sub)
  intro q hq
  rw [mem_IF]
  intro i hi
  by_cases hb : i ∈ B
  · exact (mem_IF _ _ _ _ _).mp hq i hb
  have sub := insert_subset_iff.mpr ⟨hi,basis.sub⟩
  have inc : zRank L n2 (insert i B) j hj = zRank L n2 B j hj + vInc L n2 B i j hj :=
    (increment (ordinary L n2) B i j hj).1
  rcases (advance full first basis.sub hi hb).1 with hv|hv
  · have h₁ := z_add L n2 (insert i B) j hj
    have h₂ := z_add L n2 B j hj
    have e := Submodule.eq_of_le_of_finrank_le (if_anti L B j hj (subset_insert i B))
      (by omega)
    exact (mem_IF L (insert i B) j hj q).mp (e.symm ▸ hq) i (mem_insert_self _ _)
  · have ext : Direct L (insert i B) hj := (direct_rank full sub j hj).mpr (by
      rw [inc,hv,hd,card_insert_of_notMem hb,add_mul,one_mul])
    exact False.elim (hb (basis.maximal _ (subset_insert i B) sub ext (mem_insert_self _ _)))

structure TwoReadings (L : ι → Parent K n) (B E : Finset ι) (h : j+2 ≤ n) : Prop where
  lower : Function.Surjective (joint L B ((Nat.le_add_right j 2).trans h))
  higher : ∀ x : Tuple L B h, ∃ q ∈ IP K n (j+2) h, joint L B h q = x
  kerLower : IF L B j ((Nat.le_add_right j 2).trans h) = IF L E j ((Nat.le_add_right j 2).trans h)
  kerHigher : IP K n (j+2) h ⊓ IF L B (j+2) h = IP K n (j+2) h ⊓ IF L E (j+2) h

theorem readings_both (full : Full L n3 E) (first : First L n3 E j step)
    (basis : MaximalBlocks L B (show j ≤ n by omega) E) :
    TwoReadings L B E step := by
  have n2 : 2 ≤ n := by omega
  have hj : j ≤ n := by omega
  have he := lower_kernel full first basis
  have hD := z_add L n2 E j hj
  have hB := z_add L n2 B j hj
  rw [he] at hB
  have ez := Nat.add_right_cancel (hB.trans hD.symm)
  have eb := scaled full first basis.sub
  have ek : kRank L n2 B (j+2) step = kRank L n2 E (j+2) step := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos hj)
    rw [eb,ez,scaled full first (Subset.refl E)]
  refine ⟨(direct_iff _ _ _).mp basis.direct,?_,he,?_⟩
  · let f := (readings (ordinary L n2) B (j+2) step).domRestrict
      (ker (targetRead (ordinary L n2) (j+2) step))
    let : FiniteDimensional K (readingSpace L B (j+2) step) := readingFinite L B step
    have hd : finrank K (range f) = finrank K (readingSpace L B (j+2) step) := by
      change kRank L n2 B (j+2) step = _
      rw [tuple_dim (n3 := n3) (fun i hi => full i (basis.sub hi))]
      apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos hj)
      rw [eb,(direct_rank full basis.sub j hj).mp basis.direct]
      ac_rfl
    have sur : Function.Surjective f := range_eq_top.mp (Submodule.eq_top_of_finrank_eq hd)
    intro x
    obtain ⟨q,hq⟩ := sur x
    exact ⟨q.val,q.property,hq⟩
  · have h₁ := k_add L n2 E (j+2) step
    have h₂ := k_add L n2 B (j+2) step
    rw [ek] at h₂
    exact (Submodule.eq_of_le_of_finrank_le
      (inf_le_inf_left (IP K n (j+2) step) (if_anti L B (j+2) step basis.sub))
      (Nat.add_left_cancel (h₂.trans h₁.symm)).le).symm

end Paper1.Blocks
