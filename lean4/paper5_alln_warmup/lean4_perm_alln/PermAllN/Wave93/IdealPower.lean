module
public import PermAllN.Wave93.CommonPencil
public import PermAllN.Wave93.Cost

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

def ann (K : Type*) [Field K] (n : ℕ) : Ideal (Poly K n) where
  carrier := {p | act p (target K n).val = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change act a (target K n).val = 0 at ha
    change act b (target K n).val = 0 at hb
    simp [ha,hb]
  smul_mem' := by
    intro a b hb
    change act b (target K n).val = 0 at hb
    change act (a*b) (target K n).val = 0
    rw [act_mul,hb,map_zero]

def raw (L : I → Parent K n) : Poly K n →ₗ[K] Total K I n :=
  LinearMap.pi fun i => slotMap (L i)

def idealPart (K : Type*) [Field K] (n j s : ℕ) : Submodule K (Poly K n) :=
  opSpace K n (j+2*s) ⊓ (ann K n ^ s).restrictScalars K

def trueF (L : I → Parent K n) (j s : ℕ) := (idealPart K n j s).map (raw L)

theorem raw_pack (L : I → Parent K n) {j} (D : Op K n j) :
    raw L D.val = pack K I n j (joint L j D) :=
  funext fun i => (embed_joint L D i).symm

theorem trueF_one (L : I → Parent K n) (j : ℕ) :
    trueF L j 1 = root L (j+2) := by
  have e : idealPart K n j 1 = opSpace K n (j+2) ⊓ (ann K n).restrictScalars K := by
    rw [idealPart,pow_one,Nat.mul_one]
  rw [trueF,e]
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    let D : J K n (j+2) := ⟨⟨p,hp.1⟩,hp.2⟩
    exact ⟨_,⟨D,rfl⟩,(raw_pack L D.val).symm⟩
  · rintro ⟨_,⟨D,rfl⟩,rfl⟩
    exact ⟨D.val.val,⟨D.val.property,D.property⟩,raw_pack L D.val⟩

theorem trueF_step (L : I → Parent K n) (j s : ℕ) (q : J K n 2) :
    (trueF L j s).map (action L q) ≤ trueF L j (s+1) := by
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  refine ⟨p*q.val.val,⟨?_,?_⟩,?_⟩
  · rw [show j+2*(s+1) = j+2*s+2 by omega]
    exact (mulOp (⟨p,hp.1⟩ : Op K n (j+2*s)) q.val).property
  · change p*q.val.val ∈ ann K n ^ (s+1)
    rw [pow_succ]
    exact Ideal.mul_mem_mul (show p ∈ ann K n ^ s from hp.2)
      (show q.val.val ∈ ann K n from q.property)
  · funext i
    change slotMap (L i) (p*q.val.val) = sqMul _ (slotMap (L i) p)
    rw [slotMap_mul,sqMul_comm]

theorem filtration_le (L : I → Parent K n) (j s : ℕ) :
    filtration L j (s+1) ≤ trueF L j (s+1) := by
  rw [filtration]
  induction s with
  | zero => rw [zero_add,trueF_one]; exact le_rfl
  | succ s ih =>
    rw [iter_add]
    exact iSup_le fun r => (Submodule.map_mono ih).trans (trueF_step L j (s+1) r)

def trueFlag (L : I → Parent K n) (q : J K n 2) (j s : ℕ) :=
  E K I n j ⊓ (trueF L j s).comap (action L q ^ s)

theorem flag_step (L : I → Parent K n) (q : J K n 2) (j s : ℕ) :
    trueFlag L q j s ≤ trueFlag L q j (s+1) := by
  intro x hx
  refine ⟨hx.1,?_⟩
  change (action L q ^ (s+1)) x ∈ trueF L j (s+1)
  rw [pow_succ',mul_apply_eq_comp]
  exact trueF_step L j s q ⟨_,hx.2,rfl⟩

abbrev mixedProducts (L : I → Parent K n) (q : J K n 2) (j s : ℕ) :=
  iter (P := ↥(J K n 2)) (action L) (liftSpace L q j) s

variable [Fintype I] [CharZero K]

theorem ideal_GP_plus (L : I → Parent K n) (q : J K n 2) (j : ℕ)
    (hp : ∀ r, rk (pencil L j r) ≤ rk (pencil L j q)) (s : ℕ) :
    mixedProducts L q j (s+1) ≤ trueF L j (s+1) ⊔
      (trueFlag L q j (s+2)).map (action L q ^ (s+1)) := by
  apply (physical_GP_plus L q j hp s).trans
  apply sup_le_sup (filtration_le L j s)
  apply Submodule.map_mono
  exact inf_le_inf le_rfl (Submodule.comap_mono (filtration_le L j (s+1)))

end PermAllN.Wave93
