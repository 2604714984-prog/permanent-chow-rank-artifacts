module

public import PermExit1.F4Ranks
public import PermExit1.F4Shadow

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

section
variable (L : ι → Parent K n) (hn : 2 ≤ n) (D : Finset ι) (j : ℕ) (hj : j ≤ n)

theorem totals (π : Fin D.card ≃ ↥D) :
    zRank L hn D j hj = ∑ t, vInc L hn (prior π t) (π t) j hj ∧
    kRank L hn D j hj = ∑ t, bInc L hn (prior π t) (π t) j hj := by
  classical
  let E (l : Fin (D.card+1)) := (univ.filter (fun i : Fin D.card => i.val < l.val)).image
    (fun i => (π i).val)
  have h₀ : E 0 = ∅ := by simp [E]
  have he : E (Fin.last D.card) = D := by
    ext i
    simp only [E,mem_image,mem_filter,mem_univ,true_and,Fin.val_last,Fin.is_lt,true_and]
    exact ⟨by rintro ⟨t,rfl⟩;exact (π t).property, fun hi => ⟨π.symm ⟨i,hi⟩,by simp⟩⟩
  have hs (t) : E (Fin.succ t) = insert (π t).val (prior π t) := by
    ext i
    simp only [E,prior,Fin.val_succ,Nat.lt_succ_iff,mem_insert,mem_image,mem_filter,
      mem_univ,true_and,le_iff_lt_or_eq]
    constructor
    · rintro ⟨a,ha,rfl⟩
      rcases ha with ha|ha
      · exact Or.inr ⟨a,ha,rfl⟩
      · exact Or.inl (congrArg (fun x => (π x).val) (Fin.ext ha))
    · rintro (rfl|⟨a,ha,rfl⟩)
      · exact ⟨t,Or.inr rfl,rfl⟩
      · exact ⟨a,Or.inl ha,rfl⟩
  have telesc (f : Finset ι → ℕ) (u : Fin D.card → ℕ) (h : f ∅ = 0)
      (hu : ∀ t, f (insert (π t).val (prior π t)) = f (prior π t) + u t) :
      f D = ∑ t,u t := by
    have eq := (Fin.sum_univ_castSucc (fun l => f (E l))).symm.trans
      (Fin.sum_univ_succ (fun l => f (E l)))
    have hc (t : Fin D.card) : E t.castSucc = prior π t := rfl
    simp only [hs,hc,hu,he,h₀,h,zero_add,sum_add_distrib] at eq
    exact Nat.add_left_cancel eq
  have hz : zRank L hn ∅ j hj = 0 := by
    have e := (readings (ordinary L hn) ∅ j hj).finrank_range_add_finrank_ker
    rw [empty_readings,finrank_top] at e
    exact Nat.add_right_cancel (e.trans (Nat.zero_add _).symm)
  have hk : kRank L hn ∅ j hj = 0 := by
    have e := (contact_eq (readings (ordinary L hn) ∅ j hj) (targetRead (ordinary L hn) j hj)).1
    change kRank L hn ∅ j hj + _ = zRank L hn ∅ j hj at e
    omega
  exact ⟨telesc (fun E => zRank L hn E j hj) (fun t => vInc L hn (prior π t) (π t) j hj) hz fun t => (increment (ordinary L hn) _ _ j hj).1,
    telesc (fun E => kRank L hn E j hj) (fun t => bInc L hn (prior π t) (π t) j hj) hk fun t => (increment (ordinary L hn) _ _ j hj).2.1⟩

end
variable (L : ι → Parent K n) (D : Finset ι)
theorem first_total (j : ℕ) (n3 : 3 ≤ n) (h : j+2 ≤ n) (first : First L n3 D j h) :
    n.choose j * kRank L (by omega) D (j+2) h = n.choose (j+2) * zRank L (by omega) D j (by omega) := by
  let π := (D.equivFin).symm
  rw [(totals _ _ _ _ _ π).2,(totals _ _ _ _ _ π).1,mul_sum,mul_sum]
  exact sum_congr rfl fun t _ => first π t

theorem zero_rank [CharZero K] (hn : 2 ≤ n) (hne : D ≠ ∅) (nz : ∀ i t, L i t ≠ 0) :
    zRank L hn D 0 (by omega) = 1 := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
  have he : IF L D 0 (by omega) = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    have hz := (mem_IF L D _ _ a).mp ha i hi
    have hc : a.val ∈ MvPolynomial.homogeneousSubmodule (Cell n) K 0 := a.property
    rw [MvPolynomial.homogeneousSubmodule_zero,Submodule.mem_one] at hc
    obtain ⟨c,hc⟩ := hc
    have hc : a.val = MvPolynomial.C c := hc.symm
    have hP : (term (L i)).val ≠ 0 := fun h => (nonzeroProduct _).mpr (nz i) (Subtype.ext h)
    rw [hc,show MvPolynomial.C c = c • (1 : Poly K n) by simp [MvPolynomial.smul_eq_C_mul],
      map_smul,LinearMap.smul_apply,act_one] at hz
    exact Subtype.ext (hc.trans (by rw [(smul_eq_zero.mp hz).resolve_right hP,map_zero];rfl))
  have e := z_add L hn D 0 (by omega)
  rw [he,finrank_bot,add_zero] at e
  rw [e]
  change finrank K (Hom K n 0) = 1
  unfold Hom
  rw [MvPolynomial.homogeneousSubmodule_zero,Submodule.one_eq_span,finrank_span_singleton (by simp)]

theorem zeroSource [CharZero K] (n3 : 3 ≤ n) (nz : ∀ i t, L i t ≠ 0)
    (full : Full L n3 D) (ne : D ≠ ∅) (first : First L n3 D 0 (by omega)) :
    kRank L (by omega) D 2 (by omega) = n.choose 2 ∧ Same L n3 D := by
  have n2 : 2 ≤ n := by omega
  have hk := first_total L D 0 n3 (by omega) first
  rw [Nat.choose_zero_right,one_mul,zero_rank _ _ _ ne nz,mul_one] at hk
  refine ⟨hk,?_⟩
  have he (i) (hi : i ∈ D) : IP K n 2 n2 ⊓ IF L D 2 n2 =
      IP K n 2 n2 ⊓ Ann (term (L i)) 2 n2 := by
    apply Submodule.eq_of_le_of_finrank_le (inf_le_inf_left _ (iInf₂_le i hi))
    have ha := restrict_rank_add (read (L i) 2 n2) (IP K n 2 n2)
    rw [rk,range_domRestrict,full_read n2 (full i hi),finrank_top,read_ker] at ha
    have hb := k_add L n2 D 2 n2
    rw [hk] at hb
    rw [← full_rank (full i hi).1 2 n2] at hb
    unfold Htrue at hb
    exact (Nat.add_left_cancel (ha.trans hb.symm)).le
  intro i hi k hk Q hQ
  have e := (he i hi).symm.trans (he k hk)
  rw [← mem_Ann _ n2,← mem_Ann _ n2]
  exact ⟨fun h => (show Q ∈ IP K n 2 n2 ⊓ Ann (term (L k)) 2 n2 by rw [← e];exact ⟨hQ,h⟩).2,
    fun h => (show Q ∈ IP K n 2 n2 ⊓ Ann (term (L i)) 2 n2 by rw [e];exact ⟨hQ,h⟩).2⟩

end PermExit1.F4_0
