module
public import PermExit4.Weights
public import PermExit4.MaxRank

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
  {m : ℕ} {P : V} {φ : Y → V}

variable {R : Subalgebra K (Y → K)} [Nonempty Y] [NoZeroDivisors R] [CharZero K]

def Witness (K : Type*) [Field K] [Module K V] (φ : Y → V) (P : V)
    (U : Set (Fin m → Y)) :=
  ∃ s μ, Balanced K φ P s μ ∧
    s.card ≤ ((2*m-1) * finrank K (hull K φ)).descFactorial m ∧ ∀ y ∈ s, y ∈ U

theorem pool_basis {A : Type*} [Fintype A] (v : A → Y)
    (hi : LinearIndependent K (liftPoint K φ ∘ v))
    (hspan : Submodule.span K (Set.range (liftPoint K φ ∘ v)) = hull K φ)
    (hφ : Regular R φ) (hm : 0 < m) (hb : ((m : K), P) ∈ hull K φ)
    {U : Set (Fin m → Y)} (hu : Patch R U) : Witness K φ P U := by
  classical
  let w := liftPoint K φ ∘ v
  let W := Submodule.span K (Set.range w)
  let B := Basis.span hi
  choose l hl using fun a => (B.coord a).exists_extend
  have recover (z : K × V) (hz : z ∈ hull K φ) : ∑ a, l a z • w a = z := by
    let q : W := ⟨z, by rw [← hspan] at hz; exact hz⟩
    have e (a : A) : l a z = B.repr q a := LinearMap.congr_fun (hl a) q
    have h := congrArg W.subtype (B.sum_repr q)
    rw [map_sum] at h
    simp only [map_smul] at h
    simp_rw [e]
    simpa [B, Basis.span_apply,w,W,q] using h
  have hn : Nonempty A := by
    by_contra! h
    have he := congrArg Prod.fst (recover _ hb)
    simp at he
    exact Nat.cast_ne_zero.mpr hm.ne' he.symm
  let M := 2*m-1
  have : NeZero M := ⟨by unfold M; omega⟩
  let J := Fin M × A
  let b := fun a : A => (univ : Finset J).filter (fun j => j.2 = a)
  have bs (a : A) : (b a).card = M := by
    have e : b a = univ ×ˢ ({a} : Finset A) := by
      ext ⟨i,j⟩
      rw [mem_product]
      simp [b]
    rw [e]; simp
  have bp (a i : A) (h : a ≠ i) : Disjoint (b a) (b i) := by
    simp [b,Finset.disjoint_left]
    exact fun _ h1 h2 => h (h1.symm.trans h2)
  let o : J → Y := fun j => v j.2
  let u := fun (x : J → Y) j a => l a (liftPoint K φ (x j))
  let c := fun a => l a ((m : K),P)
  have ho : equation (u o) c = repeatOps b c := by
    funext a
    have he (j : J) : u o j a = if j.2 = a then 1 else 0 := by
      have e : u o j a = B.coord a (B j.2) := by
        simpa [B,Basis.span_apply,u,o] using LinearMap.congr_fun (hl a) (B j.2)
      rw [e]
      simp [Basis.coord_apply,Finsupp.single_apply]
    simp only [equation, he, ite_smul, one_smul, zero_smul, repeatOps, block,b,sum_filter]
  have hreg (j : J) (a : A) : (fun x => u x j a) ∈ powerRing R J := by
    have hv : Regular R (liftPoint K φ) := by
      have hh := (regular_const (R := R) ((1 : K), (0 : V))).add
        (hφ.map (LinearMap.inr K K V))
      unfold liftPoint
      simpa using hh
    exact power_coord (hv (l a)) j
  have := power_domain R J
  obtain ⟨p,hp,h0,h⟩ := rank_and_moments (d := m) hreg o b bp
    (fun i => by rw [bs]; unfold M; omega) ho
  have h1 : Patch R {x | p x ≠ 0} := ⟨p,hp,⟨o,h0⟩,fun _ => id⟩
  have h2 := patch_family (fun e : Fin m ↪ J => patch_pull hu e) univ
  obtain ⟨_,_,⟨x,hx⟩,hg⟩ := patch_inter h1 h2
  obtain ⟨L,hL,hv⟩ := vector_moments (h x (hg x hx).1).1 w
  have eq (j : J) : ∑ a, u x j a • w a = liftPoint K (φ ∘ x) j :=
    recover _ (Submodule.subset_span ⟨x j,rfl⟩)
  have et : ∑ a, c a • w a = ((m : K),P) := recover _ hb
  simp_rw [eq,et] at hv
  have card : Fintype.card J = (2*m-1) * finrank K (hull K φ) := by
    rw [← hspan, finrank_eq_card_basis B]
    simp [J,M]
  unfold Witness
  rw [← card]
  exact ordered_measure (x := x) (φ := φ) (fun e => (hg x hx).2 e (mem_univ _)) hL hv

theorem open_witness [FiniteDimensional K (hull K φ)] (hφ : Regular R φ)
    (hm : 0 < m) (hb : ((m : K), P) ∈ hull K φ)
    {U : Set (Fin m → Y)} (hu : Patch R U) : Witness K φ P U := by
  obtain ⟨A,v,_,hs,hi⟩ := exists_linearIndependent' K (liftPoint K φ)
  have : Module.Finite K (Submodule.span K (Set.range (liftPoint K φ ∘ v))) := by
    rw [hs]; exact (inferInstance : FiniteDimensional K (hull K φ))
  let _ := (Basis.span hi).linearIndependent.finite
  let _ := Fintype.ofFinite A
  exact pool_basis v hi hs hφ hm hb hu

end PermExit4

