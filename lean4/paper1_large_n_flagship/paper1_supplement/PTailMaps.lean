import PermExit1.MergePair
import PermExit1P3.Switch
import PermExit1P3.Mass

/-! The strict scalar tail estimate starts with an arbitrary weighted
identity. The tail may be nonempty. The partition need not come from
any particular ordering of the summands. -/
noncomputable section
namespace Paper1.Tail
open PermExit1 PermExit1.F4_0 Perm86.Merge.W PermExit1P3 PermExit1P3.Book
open Finset Module LinearMap
open scoped Classical

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
universe u v
variable {K : Type u} [Field K] [CharZero K] {ι : Type v} [Fintype ι] {n j : ℕ}
variable {L : ι → Parent K n} {w : ι → K} {C V : Finset ι}

theorem primary_bound (n : ℕ) : primary n ≤ n := by
  simp [primary,endW]
  omega

theorem complement_degree (hn : 3 ≤ n) : n - primary n = n/2 + 2 := by
  simp [primary,endW]
  omega

/-- The two order-p ranks add up to the board dimension, with the first
rank taken on the actual annihilator of the prescribed subfamily. -/
theorem gap_rank (L : ι → Parent K n) (hn : 2 ≤ n) (C : Finset ι) (hj : j ≤ n) :
    (finrank K (range (((diff hj).flip (target K n)).domRestrict (IF L C j hj))) : ℝ) =
      (ledger L hn univ).gap C j := by
  have h : F4_0.loss L hn C j hj = finrank K (range
      (((diff hj).flip (target K n)).domRestrict (IF L C j hj))) := by
    unfold F4_0.loss
    rw [ordinary_ker]
    rfl
  rw [← h,gap,cost L hn C hj,eq_sub_iff_add_eq,← Nat.cast_add,
    (balanceRanks L hn C j hj).2,layer,Nat.cast_pow]

theorem contact_rank (L : ι → Parent K n) (hn : 2 ≤ n) (V : Finset ι) (hj : j ≤ n) :
    (finrank K ↥(Z L V j hj ⊓ Pspace K n j hj) : ℝ) = (ledger L hn univ).c V j := by
  rw [← boardContact L hn univ V hj,ranks,boardAt,dite_eq_left hj,dite_eq_left hj,
    inf_comm,← Submodule.map_inf _ (Submodule.injective_subtype _),
    ← ((Pspace K n j hj ⊓ Z L V j hj : Submodule K (Hom K n j)).equivMapOfInjective _
      (Submodule.injective_subtype _)).finrank_eq]

omit [Fintype ι] [CharZero K] in
private theorem polar_member (P : Hom K n n) (hj : j ≤ n) (x : Op K n j) :
    diff hj x P ∈ range (polarMap P (n-j) (Nat.sub_le n j)) := by
  refine ⟨⟨x.val,?_⟩,Subtype.ext rfl⟩
  rw [Nat.sub_sub_self hj]
  exact x.property

/-- The switch uses exactly the inputs annihilating C. Both target and
tail derivatives have degree n-p. -/
def maps (hn : 3 ≤ n) (ht : TrueTable w L) (split : Disjoint C V ∧ C ∪ V = univ) :
    TailMaps (ledger L (by omega) univ) C V w
      (IF L C (primary n) (primary_bound n)) (Hom K n (n-primary n)) where
  target := ((diff (primary_bound n)).flip (target K n)).domRestrict _
  parent i := ((diff (primary_bound n)).flip (term (L i))).domRestrict _
  Z := Z L V (n-primary n) (Nat.sub_le n _)
  P := Pspace K n (n-primary n) (Nat.sub_le n _)
  finite := by infer_instance
  split := split
  action x := by
    change diff (primary_bound n) x.val (target K n) =
      ∑ i, w i • diff (primary_bound n) x.val (term (L i))
    rw [← show PermExit1.eval w L = target K n from ht]
    simp only [PermExit1.eval,map_sum,map_smul]
  vanish i hi x := Subtype.ext ((mem_IF L C _ _ x.val).mp x.property i hi)
  tail i hi x := Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
    (polar_member (term (L i)) (primary_bound n) x.val))
  board x := polar_member (target K n) (primary_bound n) x.val
  gap := gap_rank L (by omega) C (primary_bound n)
  contact := by
    rw [← complement_degree hn]
    exact contact_rank L (by omega) V (Nat.sub_le _ _)

theorem switch (hn : 3 ≤ n) (ht : TrueTable w L) (split : Disjoint C V ∧ C ∪ V = univ) :
    range (((diff (primary_bound n)).flip (target K n)).domRestrict
        (IF L C (primary n) (primary_bound n))) ≤
      Z L V (n-primary n) (Nat.sub_le n _) ⊓ Pspace K n (n-primary n) (Nat.sub_le n _) ∧
    (ledger L (by omega) univ).gap C (primary n) ≤
      (ledger L (by omega) univ).c V (n/2+2) := by
  let t := maps hn ht split
  let _ := t.finite
  have h := switchOnce t
  refine ⟨h,?_⟩
  rw [← t.gap,← t.contact]
  exact_mod_cast Submodule.finrank_mono h

/-- Rank of the simultaneous readings is at most the sum of the true
local quotient dimensions, including for dependent and zero factors. -/
theorem contact_le_heights (L : ι → Parent K n) (hn : 2 ≤ n) (V : Finset ι)
    (hj : j ≤ n) : contactRank L hn V j hj ≤ ∑ i ∈ V, Htrue (L i) j hj := by
  have hf : Module.Finite K (readingSpace L V j hj) := by
    unfold readingSpace tupleSpace
    exact Module.Finite.pi (R := K) (M := fun i : V => Qi (L i) j hj)
  have hd : finrank K (readingSpace L V j hj) = ∑ i ∈ V, Htrue (L i) j hj := by
    have hf' : ∀ i : V, Module.Free K (Qi (L i) j hj) := fun _ => by unfold Qi; infer_instance
    change finrank K (∀ i : V, Qi (L i) j hj) = _
    rw [finrank_pi_fintype,sum_subtype V (fun _ => Iff.rfl) (fun i => Htrue (L i) j hj)]
    rfl
  apply ((Nat.le_add_left _ _).trans_eq (balanceRanks L hn V j hj).1).trans
  rw [← hd]
  exact Submodule.finrank_le _

theorem width_contact (L : ι → Parent K n) (hn : 2 ≤ n) (V : Finset ι)
    (narrow : ∀ i ∈ V, width (L i) (by omega) ≤ n/2) (hj : j ≤ n) :
    (ledger L hn univ).c V j ≤ V.card * ((Nat.pred (n/2+j)).choose j : ℝ) := by
  have bound (i) (hi : i ∈ V) : Htrue (L i) j hj ≤ (Nat.pred (n/2+j)).choose j := by
    obtain ⟨a,b⟩ := widthBoundH (L i) hn j hj
    have := narrow i hi
    exact (a.trans b).trans (Nat.choose_le_choose _ (by rw [Nat.pred_eq_sub_one]; omega))
  have sum := (contact_le_heights L hn V hj).trans (sum_le_sum bound)
  rw [sum_const,smul_eq_mul] at sum
  rw [cost L hn V hj]
  exact_mod_cast sum

theorem half_height (L : ι → Parent K n) (hn : 2 ≤ n) {i : ι}
    (narrow : width (L i) (by omega) ≤ n/2) : (ledger L hn univ).H i ≤ d n/2 := by
  change (Htrue (L i) (n/2) (by omega) : ℝ) ≤ (n.choose (n/2) : ℝ)/2
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  exact_mod_cast (widthBoundH_central (L i) hn narrow).1

theorem input (hn : 3 ≤ n) (ht : TrueTable w L) (split : Disjoint C V ∧ C ∪ V = univ)
    (narrow : ∀ i ∈ V, width (L i) (by omega) ≤ n/2) :
    (ledger L (by omega) univ).TailInput C V :=
  ⟨split,(switch hn ht split).2,width_contact L (by omega) V narrow (by unfold cut; omega),
    fun i hi => half_height L (by omega) (narrow i hi)⟩

end Paper1.Tail
