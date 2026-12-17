module
public import PermAllN.Wave93.Prefix
public import PermAllN.Wave93.Cost

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable {V : Type*} [AddCommGroup V] [Module K V]

def amp (d : ℕ) (U : Submodule K V) : Submodule K (Fin d → V) where
  carrier := {x | ∀ i, x i ∈ U}
  zero_mem' := fun _ => U.zero_mem
  add_mem' := fun {_ _} hx hy i => U.add_mem (hx i) (hy i)
  smul_mem' := fun c _ hx i => U.smul_mem c (hx i)

theorem amp_dim [FiniteDimensional K V] (d : ℕ) (U : Submodule K V) :
    finrank K (amp d U) = d * finrank K U := by
  let f : (Fin d → U) ≃ₗ[K] amp d U := {
    toFun := fun x => ⟨fun i => x i,fun i => (x i).property⟩
    invFun := fun y i => ⟨y.val i,y.property i⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  rw [← f.finrank_eq,Module.finrank_pi_fintype]
  simp

abbrev valley (L : I → Parent K n) (P : Finset I) (j : ℕ) := killed (W L j) P
abbrev interRoot (L : I → Parent K n) (P : Finset I) (j : ℕ) := killed (M L j) P

theorem intersection_eq (L : I → Parent K n) (P : Finset I) (j : ℕ) :
    interRoot L P j = valley L P j ⊓ M L j := by
  ext x
  exact ⟨fun h => ⟨⟨root_le L j h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

def oneStep (L : I → Parent K n) (j : ℕ) (q : Op K n 1) :
    Ambient K I n j →ₗ[K] Ambient K I n (j+1) where
  toFun x i := layerMul (x i) (read (L i) 1 q)
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

theorem step_product (L : I → Parent K n) {j : ℕ} (D : Op K n j) (q : Op K n 1) :
    oneStep L j q (joint L j D) = joint L (j+1) (mulOp D q) := by
  funext i
  apply embedLayer_injective
  change embedLayer (layerMul _ _) = _
  rw [embedLayer_layerMul,embed_joint,embed_read,embed_joint,mulOp_val,slotMap_mul]

theorem step_preserves (L : I → Parent K n) (P : Finset I) (j : ℕ) (q : Op K n 1) :
    (valley L P j).map (oneStep L j q) ≤ valley L P (j+1) ∧
    (interRoot L P j).map (oneStep L j q) ≤ interRoot L P (j+1) := by
  have hz {x} (hx : ∀ i ∈ P, x i = (0 : Layer K (Fin n) j)) (i) (hi : i ∈ P) :
      oneStep L j q x i = 0 := by
    change layerMul (x i) _ = 0
    rw [hx i hi,map_zero]; rfl
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨?_,hz hx.2⟩
    obtain ⟨D,rfl⟩ := hx.1
    exact ⟨_,(step_product L D q).symm⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨?_,hz hx.2⟩
  obtain ⟨D,rfl⟩ := hx.1
  have he : act D.val.val (target K n).val = 0 := D.property
  refine ⟨⟨mulOp D.val q,?_⟩,(step_product L D.val q).symm⟩
  change act (D.val.val * q.val) (target K n).val = 0
  rw [mul_comm,act_mul,he,map_zero]

abbrev OpMatrix (K : Type*) [Field K] (n d : ℕ) := Fin d → Fin d → Op K n 1

variable {d : ℕ}

def matStep (L : I → Parent K n) (Q : OpMatrix K n d) (j : ℕ) :
    (Fin d → Ambient K I n j) →ₗ[K] (Fin d → Ambient K I n (j+1)) :=
  LinearMap.pi fun u => ∑ v, (oneStep L j (Q u v)).comp (LinearMap.proj v)

theorem mat_preserves (L : I → Parent K n) (P : Finset I) (Q : OpMatrix K n d) (j : ℕ) :
    (amp d (valley L P j)).map (matStep L Q j) ≤ amp d (valley L P (j+1)) ∧
    (amp d (interRoot L P j)).map (matStep L Q j) ≤ amp d (interRoot L P (j+1)) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩ u
    simp only [matStep,LinearMap.pi_apply,LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun v _ => (step_preserves L P j (Q u v)).1 ⟨x v,hx v,rfl⟩
  rintro _ ⟨x,hx,rfl⟩ u
  simp only [matStep,LinearMap.pi_apply,LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun v _ => (step_preserves L P j (Q u v)).2 ⟨x v,hx v,rfl⟩

end PermAllN.Wave93
