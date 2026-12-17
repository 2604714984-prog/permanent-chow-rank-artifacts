module

public import PermExit1.F4Images

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_Chi.Kernel
open Finset Module LinearMap PermExit1.F4_0
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable {κ : Type*} [Fintype ι] [Fintype κ]

def transfer {S : ι → Submodule K (Poly K n)} {U : κ → Submodule K (Poly K n)}
    (e : ι ≃ κ) (f : Poly K n ≃ₗ[K] Poly K n) (h : ∀ i, (S i).map f.toLinearMap = U (e i)) :
    Rel S ≃ₗ[K] Rel U where
  toFun x := ⟨fun k => ⟨f (x.val (e.symm k)).val, by
    have hs : (S (e.symm k)).map f.toLinearMap = U k := by rw [h,Equiv.apply_symm_apply]
    rw [← hs]
    exact ⟨_,(x.val _).property,rfl⟩⟩, by
      change ∑ k, f (x.val (e.symm k)).val = 0
      rw [← map_sum,Equiv.sum_comp e.symm (fun i => (x.val i).val)]
      exact (congrArg f (show ∑ i, (x.val i).val = 0 from x.property)).trans (map_zero _)⟩
  invFun y := ⟨fun i => ⟨f.symm (y.val (e i)).val, by
    rw [← Submodule.mem_map_equiv,h]
    exact (y.val (e i)).property⟩,by
      change ∑ i, f.symm (y.val (e i)).val = 0
      rw [← map_sum,Equiv.sum_comp e (fun k => (y.val k).val)]
      exact (congrArg f.symm (show ∑ k, (y.val k).val = 0 from y.property)).trans (map_zero _)⟩
  left_inv x := Subtype.ext (funext fun i => Subtype.ext (by simp; rw [Equiv.symm_apply_apply]))
  right_inv y := Subtype.ext (funext fun k => Subtype.ext (by simp; rw [Equiv.apply_symm_apply]))
  map_add' x y := Subtype.ext (funext fun k => Subtype.ext (by simp))
  map_smul' r x := Subtype.ext (funext fun k => Subtype.ext (by simp))

structure Frame (L : ι → Parent K n) where
  e : SigmaN n ≃ ι
  f : Poly K n ≃ₗ[K] Poly K n
  t : ∀ s, (standard (@T K _ n) s).map f.toLinearMap = family T L (e s)
  y : ∀ s, (standard (@Y K _ n) s).map f.toLinearMap = family Y L (e s)

def normalFrame (L : ι → Parent K n) (comp : Complete L univ) : Frame L := by
  let c := Classical.choose comp
  let e := Equiv.ofBijective c.s (Classical.choose_spec comp)
  let u : (univ : Finset ι) ≃ ι := ⟨Subtype.val,fun i => ⟨i,mem_univ i⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨e.symm.trans u, changeVars (rotate c.o) (fun g => c.d g.1),?_,?_⟩
  · intro s
    change _ = T (term (L (e.symm s).val)).val
    rw [c.eq, Submodule.coe_smul_of_tower, show c.s (e.symm s) = s from e.apply_symm_apply s,
      ← twist_base]
    exact twist_T _ _ _ _
  · intro s
    change _ = Y (term (L (e.symm s).val)).val
    rw [c.eq, Submodule.coe_smul_of_tower, show c.s (e.symm s) = s from e.apply_symm_apply s,
      ← twist_base]
    exact twist_Y _ _ _ _

variable {L : ι → Parent K n}

def Frame.eT (c : Frame L) := transfer c.e c.f c.t
def Frame.eY (c : Frame L) := transfer c.e c.f c.y

theorem compatible (c : Frame L) (x : Rel (standard (@T K _ n))) (y : Rel (standard (@Y K _ n)))
    (h : ∀ s, (x.val s).val = (y.val s).val) :
    ∀ i, ((c.eT x).val i).val = ((c.eY y).val i).val :=
  fun i => congrArg c.f (h (c.e.symm i))

theorem normalize (L : ι → Parent K n) (comp : Complete L univ) :
    ∃ eT : Rel (family T L) ≃ₗ[K] Rel (standard (@T K _ n)),
    ∃ eY : Rel (family Y L) ≃ₗ[K] Rel (standard (@Y K _ n)),
    ∀ (x : Rel (family T L)) (y : Rel (family Y L)),
      (∀ i, (x.val i).val = (y.val i).val) ↔
        ∀ s, ((eT x).val s).val = ((eY y).val s).val := by
  let c := normalFrame L comp
  refine ⟨c.eT.symm,c.eY.symm,fun x y => ⟨fun h s => congrArg c.f.symm (h (c.e s)),?_⟩⟩
  intro h
  have he := compatible c (c.eT.symm x) (c.eY.symm y) h
  rwa [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at he

end PermExit1.F4_Chi.Kernel
