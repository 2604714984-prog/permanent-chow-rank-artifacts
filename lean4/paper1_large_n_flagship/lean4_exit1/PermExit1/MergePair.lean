module

public import PermExit1.MergeBook

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge.W
open PermExit1 F4_0 Finset Module LinearMap PermExit1P3
open scoped Classical
universe u v
variable {K : Type u} [Field K] [CharZero K] {n j : ℕ} {ι : Type v} [Fintype ι]
  (L : ι → Parent K n) (h : 2 ≤ n)


def atSlot (i : ι) (hj : j ≤ n) : readingSpace L univ j hj →ₗ[K] Qi (L i) j hj where
  toFun y := (show ∀ t : (univ : Finset ι), Qi (L t) j hj from y) ⟨i,mem_univ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pairingMap (w : ι → K) (hj : j ≤ n) :
    range (allReads L h j hj) →ₗ[K] Dual K (readingSpace L univ (n-j) (Nat.sub_le n j)) :=
  ∑ i, w i • (((qiPair (L i) j hj).toLinearMap.comp (component L h j hj i)).compl₂
    (atSlot L i (Nat.sub_le n j)))

omit [CharZero K] in
theorem nonsingular (w : ι → K) (nw : ∀ i, w i ≠ 0) (hj : j ≤ n) :
    Function.Injective (pairingMap L h w hj) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  change (show ∀ t : (univ : Finset ι), Qi (L t) j hj from x.val) = fun _ => 0
  funext t
  apply (qiPair (L t) j hj).injective
  rw [map_zero]
  apply LinearMap.ext
  intro y
  let z : ∀ i : (univ : Finset ι), Qi (L i) (n-j) (Nat.sub_le n j) := Pi.single t y
  let z' : readingSpace L univ (n-j) (Nat.sub_le n j) := z
  have v := LinearMap.congr_fun hx z'
  simp only [pairingMap,LinearMap.sum_apply,LinearMap.smul_apply] at v
  change (∑ i, w i * qiPair (L i) j hj (component L h j hj i x) (z ⟨i,mem_univ _⟩)) = 0 at v
  rw [sum_eq_single t.val] at v
  · have e : z ⟨t.val,mem_univ _⟩ = y := Pi.single_eq_same _ _
    rw [e] at v
    exact (mul_eq_zero.mp v).resolve_left (nw _)
  · intro i _ hi
    have ne : (⟨i,mem_univ _⟩ : (univ : Finset ι)) ≠ t := fun a => hi (congrArg Subtype.val a)
    simp [z,ne]
  · simp

theorem complement (w : ι → K) (nw : ∀ i, w i ≠ 0) (ht : TrueTable w L) (hj : j ≤ n) :
    zRank L h univ j hj + zRank L h univ (n-j) (Nat.sub_le n j) ≤
      (∑ i, Htrue (L i) j hj) + (n.choose j)^2 := by
  let A := range (allReads L h j hj)
  let D := range (allReads L h (n-j) (Nat.sub_le n j))
  let e := pairingMap L h w hj
  let f := middleForm L h w j hj
  have sub : (ker f).map e ≤ D.dualAnnihilator := by
    rintro _ ⟨x,hx,rfl⟩
    apply (D.mem_dualAnnihilator _).mpr
    intro y hy
    have v := LinearMap.congr_fun (mem_ker.mp hx) (⟨y,hy⟩ : D)
    change middleForm L h w j hj x (⟨y,hy⟩ : D) = 0 at v
    unfold e pairingMap
    unfold middleForm at v
    simp only [LinearMap.sum_apply,LinearMap.smul_apply] at v ⊢
    exact v
  have hf : ∀ i : (univ : Finset ι), Module.Free K (Qi (L i) (n-j) (Nat.sub_le n j)) :=
    fun _ => by unfold Qi; infer_instance
  have hi : FiniteDimensional K (readingSpace L univ (n-j) (Nat.sub_le n j)) := by
    unfold readingSpace tupleSpace
    have hfi : ∀ i : (univ : Finset ι), Module.Finite K (Qi (L i) (n-j) (Nat.sub_le n j)) :=
      fun _ => by unfold Qi; infer_instance
    exact inferInstanceAs (Module.Finite K (∀ i : (univ : Finset ι), Qi (L i) (n-j) (Nat.sub_le n j)))
  have le := Submodule.finrank_mono sub
  rw [← ((ker f).equivMapOfInjective e (nonsingular L h w nw hj)).finrank_eq] at le
  have dim : finrank K (readingSpace L univ (n-j) (Nat.sub_le n j)) = ∑ i, Htrue (L i) j hj := by
    change finrank K (∀ i : (univ : Finset ι), Qi (L i) (n-j) (Nat.sub_le n j)) = _
    rw [finrank_pi_fintype]
    rw [sum_subtype univ (fun _ => Iff.rfl) (fun i => Htrue (L i) j hj)]
    exact sum_congr rfl fun i _ => Htrue_complement (L i) j hj
  have u := Subspace.finrank_add_finrank_dualAnnihilator_eq D
  rw [dim] at u
  have k : (n.choose j)^2 + finrank K (ker f) = finrank K A := by
    rw [← show rk f = (n.choose j)^2 from middlePair j hj L h w ht]
    exact f.finrank_range_add_finrank_ker
  change finrank K A + finrank K D ≤ _
  omega

end Perm86.Merge.W
