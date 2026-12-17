module

public import PermExit1.F4First

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

abbrev All (ι : Type v) [Fintype ι] := (univ : Finset ι)

def PairwiseNonproportional (L : ι → Parent K n) :=
  ∀ i k, i ≠ k → ∀ r : K, term (L i) ≠ r • term (L k)

theorem complete_of_lines [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n)
    (len : Fintype.card ι = G n) (np : PairwiseNonproportional L)
    (line : Line L univ) : Complete L univ := by
  obtain ⟨c⟩ := line
  refine ⟨c,(Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩⟩
  · intro i k he
    apply Subtype.ext
    by_contra h
    apply np i k h ((c.ρ i : K) / (c.ρ k : K))
    rw [c.eq,c.eq,he,smul_smul,div_mul_cancel₀ _ (c.ρ k).ne_zero]
  · rw [Fintype.card_coe,card_univ,len,sigmaCard _ (by omega)]
    rfl

theorem sum_spaces {V : Type*} [AddCommGroup V] [Module K V] (f : ι → Submodule K V)
    (E : Finset ι) : ∑ i ∈ E, f i = ⨆ i ∈ E, f i := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    rw [sum_insert ha,ih,Submodule.add_eq_sup,Finset.iSup_insert]

end PermExit1.F4_0

namespace PermExit1.F4_T.T
open Finset Module LinearMap PermExit1.F4_0
variable {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι]

theorem complete (L : ι → Parent K n) (n3 : 3 ≤ n) (cov : T0 L (by omega))
    (len : Fintype.card ι = G n)
    (short : ∀ m < G n, ∀ A : Fin m → Parent K n, (∀ i, term (A i) ≠ 0) → ¬T0 A (by omega)) :
    (∀ i, term (L i) ≠ 0) ∧ PairwiseNonproportional L ∧ (Line L univ → Complete L univ) := by
  classical
  let V := fun F : Hom K n n => range ((diff (show 1 ≤ n by omega)).flip F)
  have h (E : Finset ι) (ne : ∀ i ∈ E, term (L i) ≠ 0)
      (inc : ∀ i, V (term (L i)) ≤ ⨆ k ∈ E, V (term (L k))) : E = univ := by
    by_contra he
    let e := E.equivFin.symm
    have hc : E.card < G n := by rw [← len,← card_univ]; exact card_lt_card (ssubset_univ_iff.mpr he)
    apply short _ hc (fun t => L (e t)) (fun t => ne _ (e t).property)
    unfold T0 at cov ⊢
    rw [sum_spaces] at cov ⊢
    apply cov.trans
    apply iSup₂_le
    intro i _
    apply (inc i).trans
    apply iSup₂_le
    intro k hk
    refine le_iSup₂_of_le (e.symm ⟨k,hk⟩) (mem_univ _) ?_
    dsimp only
    rw [Equiv.apply_symm_apply]
  have hn (i) : term (L i) ≠ 0 := by
    let E := univ.filter fun i => term (L i) ≠ 0
    have he : E = univ := by
      apply h E (fun k hk => (mem_filter.mp hk).2)
      intro k
      by_cases hz : term (L k) = 0
      · rw [hz];simp [V]
      · apply le_iSup₂_of_le k (show k ∈ E from mem_filter.mpr ⟨mem_univ _,hz⟩); exact le_rfl
    exact (mem_filter.mp (show i ∈ E by rw [he];simp)).2
  have np : PairwiseNonproportional L := by
    intro i k ne r eq
    apply notMem_erase i univ
    rw [h (univ.erase i) (fun t _ => hn t) (by
      intro a
      by_cases ha : a = i
      · subst a
        apply le_iSup₂_of_le k (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩)
        rintro _ ⟨u,rfl⟩
        exact ⟨r • u,by simp [eq]⟩
      · apply le_iSup₂_of_le a (mem_erase.mpr ⟨ha,mem_univ _⟩);exact le_rfl)]
    exact mem_univ _
  exact ⟨hn,np,complete_of_lines L n3 len np⟩

omit [Fintype ι] in
theorem zeroSource [CharZero K] (L : ι → Parent K n) (n3 : 3 ≤ n) (nz : ∀ i t, L i t ≠ 0) (D : Finset ι)
    (full : Full L n3 D) (ne : D ≠ ∅) (first : First L n3 D 0 (by omega)) :
    kRank L (by omega) D 2 (by omega) = n.choose 2 ∧ Same L n3 D :=
  F4_0.zeroSource L D n3 nz full ne first

end PermExit1.F4_T.T
