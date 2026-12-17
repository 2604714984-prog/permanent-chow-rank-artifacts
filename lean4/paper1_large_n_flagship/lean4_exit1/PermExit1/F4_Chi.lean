module

public import PermExit1.F4Coords
public import PermExit1.F4Weight
public import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_Chi.Kernel
open Finset Module LinearMap PermExit1.F4_0
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

theorem dim_zeroSum (K : Type u) [Field K] (n3 : 3 ≤ n) :
    finrank K (ZeroSum K n) = n-1 := by
  have hs : Function.Surjective (total K n) := by
    intro a
    let z : Fin n := ⟨0,by omega⟩
    exact ⟨fun i => if i = z then a else 0,by simp [total]⟩
  have he := (total K n).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hs,finrank_top,Module.finrank_self,Module.finrank_pi,Fintype.card_fin] at he
  unfold ZeroSum
  omega

def embed : Rel (standard (@Y K _ n)) →ₗ[K] Rel (standard (@T K _ n)) where
  toFun x := ⟨fun s => ⟨(x.val s).val,inclusion _ (x.val s).property⟩,x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem embed_inj : Function.Injective (embed (K := K) (n := n)) := by
  intro x y he
  exact Subtype.ext (funext fun s => Subtype.ext
    (congrArg (fun z : Rel (standard (@T K _ n)) => (z.val s).val) he))

variable [CharZero K]

def witness (n3 : 3 ≤ n) : ZeroSum K n →ₗ[K] Rel (standard (@Y K _ n)) where
  toFun u := ⟨fun s => signWeight K s • param n3 s u,by
    change ∑ s, signWeight K s • action s u = 0
    simp_rw [action_eq,row_relation n3,show ∑ i,u.val i = 0 from u.property,zero_smul]⟩
  map_add' u v := Subtype.ext (funext fun s => by simp [smul_add])
  map_smul' r u := Subtype.ext (funext fun s => by simp [smul_comm _ r])

theorem witness_inj (n3 : 3 ≤ n) : Function.Injective (witness (K := K) n3) := by
  intro x y he
  apply (param n3 (plus n)).injective
  apply smul_right_injective _ (weight_ne K (plus n))
  exact congrArg (fun z : Rel (standard (@Y K _ n)) => z.val (plus n)) he

def probe (z : Fin n) : Rel (standard (@T K _ n)) →ₗ[K] (Fin n → K) where
  toFun x a := atGrid (fun _ => spot K a) (x.val (plus n)).val -
    atGrid (fun _ => spot K z) (x.val (plus n)).val
  map_add' x y := by funext a; simp; ring
  map_smul' c x := by funext a; simp [mul_sub]

omit [CharZero K] in
theorem inj_zero {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module K U] [Module K V]
    (f : U →ₗ[K] V) (h : ∀ x, f x = 0 → x = 0) : Function.Injective f :=
  (injective_iff_map_eq_zero f).mpr h

omit [CharZero K] in
def basisEquiv (U : Type*) [AddCommGroup U] [Module K U] [Module.Finite K U]
    (h : finrank K U = n-1) : U ≃ₗ[K] (Fin (n-1) → K) :=
  LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi,Fintype.card_fin,h])

theorem upper (n3 : 3 ≤ n) :
    finrank K (Rel (standard (@T K _ n))) ≤ n-1 := by
  let z : Fin n := ⟨0,by omega⟩
  let M := (probe (K := K) z).codRestrict (ker (LinearMap.proj z : (Fin n → K) →ₗ[K] K))
    (fun x => show probe z x z = 0 from sub_self _)
  have hi : Function.Injective M := by
    apply inj_zero (K := K) (U := Rel (standard (@T K _ n))) (V := ↥(ker (LinearMap.proj z : (Fin n → K) →ₗ[K] K))) M
    intro x hx
    obtain ⟨t,ht,he⟩ := rigidity n3 x
    change t z = 0 at ht
    have ht0 (a) : t a = 0 := by
      have hp : probe z x a = 0 := congrFun (congrArg Subtype.val hx) a
      simp only [probe,LinearMap.coe_mk,AddHom.coe_mk,he,normal,canon_expand,map_smul,
        map_add,smul_eq_mul,base_at,rowAct_at,ht] at hp
      have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [show ∀ a, rowSign K (plus n) a = 1 from fun _ => rfl,← mul_add,weight_ne,hn] at hp
      exact hp
    apply Subtype.ext
    funext s
    apply Subtype.ext
    change (x.val s).val = 0
    rw [he]
    simp [normal,expand,canonical,ht0,linear_apply]
  have hs : Function.Surjective (LinearMap.proj z : (Fin n → K) →ₗ[K] K) :=
    fun a => ⟨fun _ => a,rfl⟩
  have hh := (LinearMap.proj z : (Fin n → K) →ₗ[K] K).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hs,finrank_top,Module.finrank_self,Module.finrank_pi,Fintype.card_fin] at hh
  exact (finrank_le_finrank_of_injective hi).trans (by omega)

theorem dimensions (n3 : 3 ≤ n) :
    finrank K (Rel (standard (@Y K _ n))) = n-1 ∧
    finrank K (Rel (standard (@T K _ n))) = n-1 := by
  have h₁ := finrank_le_finrank_of_injective (witness_inj (K := K) n3)
  rw [dim_zeroSum K n3] at h₁
  have h₂ := finrank_le_finrank_of_injective (embed_inj (n := n) (K := K))
  have h₃ := upper (K := K) n3
  omega

variable [Fintype ι]

omit [CharZero K] in
theorem joint (S : ι → Submodule K (Poly K n)) :
    range (addImages S) = ⨆ i, S i := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact (⨆ i, S i).sum_mem fun i _ => (le_iSup S i : S i ≤ _) (x i).property
  · apply iSup_le
    intro i y hy
    refine ⟨Pi.single i (⟨y,hy⟩ : S i),?_⟩
    rw [addImages,LinearMap.coe_mk,AddHom.coe_mk,sum_eq_single i]
    · simp
    · intro j _ h; simp [h]
    · simp

theorem torus (L : ι → Parent K n) (n3 : 3 ≤ n) (comp : Complete L univ) :
    (∀ i, finrank K (family Y L i) = n-1) ∧
    finrank K ↥(⨆ i, family Y L i) = (G n-1)*(n-1) ∧ delta L = n-1 := by
  let c := normalFrame L comp
  have hi (i) : finrank K (family Y L i) = n-1 := by
    obtain ⟨s,rfl⟩ := c.e.surjective i
    rw [← c.y,← (c.f.submoduleMap _).finrank_eq]
    exact (param (K := K) n3 s).finrank_eq.symm.trans (dim_zeroSum K n3)
  have hd : delta L = n-1 := c.eY.finrank_eq.symm.trans (dimensions n3).1
  refine ⟨hi,?_,hd⟩
  have he := (addImages (family Y L)).finrank_range_add_finrank_ker
  rw [joint,finrank_pi_fintype] at he
  simp only [hi,sum_const,card_univ,nsmul_eq_mul,← Fintype.card_congr c.e,
    sigmaCard n (by omega)] at he
  unfold delta Rel at hd
  rw [hd] at he
  change _ + (n-1) = G n * (n-1) at he
  rw [Nat.sub_mul,one_mul,← he,Nat.add_sub_cancel]

theorem tangent (L : ι → Parent K n) (n3 : 3 ≤ n) (comp : Complete L univ) :
    (∀ i, family Y L i ≤ family T L i) ∧
    Nonempty (↥(ker (sumT L (by omega))) ≃ₗ[K] (Fin (n-1) → K)) ∧ Delta L = n-1 ∧ delta L = n-1 := by
  rw [ker_sumT]
  have hd : Delta L = n-1 := (normalFrame L comp).eT.finrank_eq.symm.trans (dimensions n3).2
  exact ⟨fun _ => inclusion _,⟨basisEquiv (K := K) (n := n) (Rel (family T L)) hd⟩,hd,(torus L n3 comp).2.2⟩

end PermExit1.F4_Chi.Kernel
