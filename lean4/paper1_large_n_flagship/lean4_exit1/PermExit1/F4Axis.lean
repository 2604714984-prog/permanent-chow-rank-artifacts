module

public import PermExit1.F4Read

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def Active (P : Parent K n) (o : Bool) (a : Fin n) :=
  ∃ x y : Fin n → K, act (quad o a x y).val (term P).val ≠ 0

theorem dir_single (K : Type u) [Field K] (o : Bool) (a i : Fin n) :
    dir K o a (Pi.single i 1) = cellOp K (pos o a i) := by
  simp [dir,Pi.single_apply,ite_smul]

theorem inactive (P : Parent K n) (o : Bool) (h : ∀ a, ¬Active P (!o) a) :
    SameColumn o (term P).val := by
  intro j a b
  have he : act (quad (!o) j (Pi.single b 1) (Pi.single a 1)).val (term P).val = 0 :=
    by_contra fun e => h j ⟨_,_,e⟩
  rw [quad,dir_single,dir_single] at he
  rw [← pair_act]
  cases o <;> exact he

def cross (K : Type u) [Field K] (a b j k : Fin n) :=
  cellPair K (a,j) (b,k) - cellPair K (b,j) (a,k)

variable [CharZero K]

theorem cross_mem (hn : 2 ≤ n) (a b j k : Fin n) : cross K a b j k ∈ J_phys K n hn := by
  rw [J_phys,IP,mem_Ann,cross]
  have he : cellPair K (b,j) (a,k) = cellPair K (a,k) (b,j) := Subtype.ext (mul_comm _ _)
  rw [he]
  exact rectangle_ann _ _ _ _

theorem cross_hit (P : Parent K n) (nz : ∀ i, P i ≠ 0)
    (kill : SameColumn true (term P).val) {π : Equiv.Perm (Fin n)} (hp : OneColumn false P π)
    (j k : Fin n) (jk : j ≠ k) (a b : Fin n)
    (ha : P (π j) (a,j) ≠ 0) (hb : P (π k) (b,k) ≠ 0) :
    act (cross K a b j k).val (term P).val ≠ 0 := by
  have hz : P (π k) (a,k) = 0 :=
    single_support P nz true kill (π.injective.ne jk) j k a ha
  rw [cross,Submodule.coe_sub,map_sub,LinearMap.sub_apply,pair_act,pair_act]
  change pderiv (pos false b k) (pderiv (pos false a j) _) -
    pderiv (pos false a k) (pderiv (pos false b j) _) ≠ _
  rw [second_slots P false hp,second_slots P false hp,ite_eq_right jk.symm,ite_eq_right jk.symm]
  change _ - (P (π j) (b,j) * P (π k) (a,k)) • _ ≠ _
  rw [hz,mul_zero,zero_smul,sub_zero]
  exact smul_ne_zero (mul_ne_zero ha hb) (by simp [subprod,prod_ne_zero_iff,nz])

theorem active_exists (L : ι → Parent K n) (n3 : 3 ≤ n) (D : Finset ι)
    (nz : ∀ i t, L i t ≠ 0) (sp : Span L n3 D) (same : Same L n3 D) :
    ∃ o a, ∀ i ∈ D, Active (L i) o a := by
  have hn : 2 ≤ n := by omega
  by_cases h : ∃ o a i, i ∈ D ∧ Active (L i) o a
  · obtain ⟨o,a,i,hi,x,y,he⟩ := h
    exact ⟨o,a,fun k hk => ⟨x,y,fun hz => he ((same i hi k hk _ (quad_mem hn o a x y)).mpr hz)⟩⟩
  push Not at h
  have kill (o) (i) (hi : i ∈ D) := inactive (L i) o (fun a => h _ a i hi)
  have has (i) (hi : i ∈ D) := column_slots (L i) (nz i) false (kill false i hi)
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨i,hi,t,ht⟩ := span_entry L n3 D sp (z,z)
  obtain ⟨π,hπ⟩ := has i hi
  obtain ⟨j,rfl⟩ := π.surjective t
  have je : j = z := by by_contra ne;exact ht (hπ j z ne z)
  subst j
  obtain ⟨l,lz,_⟩ := F4_T.T.spare n3 z z
  obtain ⟨k,kz,kl⟩ := F4_T.T.spare n3 z l
  obtain ⟨r,hr,u,hu⟩ := span_entry L n3 D sp (z,l)
  obtain ⟨σ,hσ⟩ := has r hr
  obtain ⟨j,rfl⟩ := σ.surjective u
  have je : j = l := by by_contra ne;exact hu (hσ j l ne z)
  subst j
  obtain ⟨b,hb⟩ := column_entry false (L i) (nz i) hπ k
  have hx := cross_hit (L i) (nz i) (kill true i hi) hπ z k kz.symm z b ht hb
  exfalso
  apply hx
  apply (same i hi r hr _ (cross_mem hn z b z k)).mpr
  rw [cross,Submodule.coe_sub,map_sub,LinearMap.sub_apply,pair_act,pair_act]
  have he (a) (ha : l ≠ a) : L r (σ a) (pos false z a) = 0 :=
    single_support _ (nz r) true (kill true r hr) (σ.injective.ne ha) l a z hu
  change pderiv (pos false b k) (pderiv (pos false z z) _) -
    pderiv (pos false z k) (pderiv (pos false b z) _) = _
  rw [second_slots _ _ hσ,second_slots _ _ hσ,he z lz,he k kl.symm]
  simp

end PermExit1.F4_0
