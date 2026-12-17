module

public import PermExit1.F3Direction
public import PermExit1.F3Fifth
public import PermExit1.F3Rat

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset MvPolynomial Bridge

variable {K : Type*} [Field K] {n : ℕ}

/-- Ambient products throughout this file are genuine slot convolution. -/
def convolve (U V : Ambient K n) : Ambient K n := Submodule.map₂ sqMul U V

local infixl:70 " ⋆ₛ " => convolve

theorem convComm (U V : Ambient K n) : U ⋆ₛ V = V ⋆ₛ U := by
  apply le_antisymm <;> apply Submodule.map₂_le.mpr <;>
    intro x hx y hy <;> rw [sqMul_comm] <;> exact Submodule.apply_mem_map₂ _ hy hx

theorem convAssoc (U V W : Ambient K n) : (U ⋆ₛ V) ⋆ₛ W = U ⋆ₛ (V ⋆ₛ W) := by
  apply le_antisymm
  · rw [convComm]
    apply Submodule.map₂_le.mpr
    intro w hw
    change U ⋆ₛ V ≤ (U ⋆ₛ (V ⋆ₛ W)).comap (sqMul w)
    apply Submodule.map₂_le.mpr
    intro u hu v hv
    rw [Submodule.mem_comap,sqMul_comm,sqMul_assoc]
    exact Submodule.apply_mem_map₂ _ hu (Submodule.apply_mem_map₂ _ hv hw)
  · apply Submodule.map₂_le.mpr
    intro u hu
    change V ⋆ₛ W ≤ ((U ⋆ₛ V) ⋆ₛ W).comap (sqMul u)
    apply Submodule.map₂_le.mpr
    intro v hv w hw
    rw [Submodule.mem_comap,← sqMul_assoc]
    exact Submodule.apply_mem_map₂ _ (Submodule.apply_mem_map₂ _ hu hv) hw

def slotPower (U : Ambient K n) : ℕ → Ambient K n :=
  multiples U (Submodule.span K {unit K ∅})

theorem slotSucc (U : Ambient K n) (j : ℕ) :
    slotPower U (j+1) = U ⋆ₛ slotPower U j := rfl

theorem slotPowerZero (U V : Ambient K n) : slotPower U 0 ⋆ₛ V = V := by
  change Submodule.map₂ sqMul (Submodule.span K {unit K ∅}) V = V
  rw [Submodule.map₂_span_singleton_eq_map]
  exact le_antisymm (by rintro _ ⟨v,hv,rfl⟩;rwa [sqMul_one]) (fun v hv ↦ ⟨v,hv,sqMul_one v⟩)

theorem slotOne (U : Ambient K n) : slotPower U 1 = U := by
  rw [slotSucc,convComm,slotPowerZero]

theorem slotAdd (U : Ambient K n) (j k : ℕ) :
    slotPower U (j+k) = slotPower U j ⋆ₛ slotPower U k := by
  induction j with
  | zero => rw [zero_add,slotPowerZero]
  | succ j ih => rw [Nat.succ_add,slotSucc,ih,slotSucc,convAssoc]

theorem slotProduct (U V : Ambient K n) (j : ℕ) :
    slotPower (U ⋆ₛ V) j = slotPower U j ⋆ₛ slotPower V j := by
  induction j with
  | zero => rw [slotPowerZero];rfl
  | succ j ih =>
    rw [slotSucc,ih,slotSucc,slotSucc,convAssoc,convAssoc,← convAssoc V,
      convComm V (slotPower U j),convAssoc]

theorem slotPowerBound {U J : Ambient K n} {r : ℕ} (h : U ≤ slotPower J r) (b : ℕ) :
    slotPower U b ≤ slotPower J (b*r) := by
  induction b with
  | zero => rw [zero_mul]; exact le_rfl
  | succ b ih =>
    rw [slotSucc,Nat.succ_mul,add_comm,slotAdd]
    exact Submodule.map₂_le_map₂ h ih

theorem absorptionPowers (Z X J : Ambient K n) (d : ℕ) (hd : d ∈ ({3,5} : Finset ℕ))
    (base : Z ⋆ₛ X ≤ slotPower J ((d+1)/2)) (b k : ℕ) :
    let D := (b+1)*d+1+2*k
    let q := (b+1)*((d+1)/2)+k
    let W := slotPower Z (b+1) ⋆ₛ X ⋆ₛ slotPower J k
    W ⋆ₛ slotPower X b ≤ slotPower J q ∧ 2*q = D+b := by
  dsimp only
  constructor
  · rw [convAssoc _ (slotPower J k),convComm (slotPower J k),← convAssoc,
      convAssoc _ X,← slotSucc,← slotProduct,slotAdd J]
    exact Submodule.map₂_le_map₂_left (slotPowerBound base _)
  · simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl <;> omega

theorem physicalPowers (L : Parent K n) (M : Submodule K (Poly K n)) (j : ℕ) :
    (M^j).map (slotMap L) = slotPower (M.map (slotMap L)) j := by
  induction j with
  | zero =>
    rw [pow_zero,Submodule.one_eq_span,Submodule.map_span,Set.image_singleton,slotMap_one]
    rfl
  | succ j ih =>
    rw [pow_succ',slotSucc,← ih]
    apply le_antisymm
    · rintro _ ⟨a,ha,rfl⟩
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro x hx y hy
        rw [slotMap_mul]
        exact Submodule.apply_mem_map₂ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    · apply Submodule.map₂_le.mpr
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact ⟨x*y,Submodule.mul_mem_mul hx hy,slotMap_mul L x y⟩

def quadForms (K : Type*) [Field K] (n : ℕ) (n2 : 2 ≤ n) :=
  (J_phys K n n2).map (opSpace K n 2).subtype

theorem quadImage (L : Parent K n) (n2 : 2 ≤ n) :
    (quadForms K n n2).map (slotMap L) = graded (J_i L n2) := by
  ext x
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact physMem L n2 ⟨q,hq⟩
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨_,⟨q,hq,rfl⟩,(embed_phi L 2 n2 q).symm⟩

def absorbers (L : Parent K n) (n2 : 2 ≤ n) (d : ℕ) : Space K n d :=
  ⨅ x : Phi L 1 (by omega),
    (slotPower (graded (J_i L n2)) ((d+1)/2)).comap
      ((sqMul (embedLayer x.val)).comp embedLayer)

theorem absorberBase (L : Parent K n) (n2 : 2 ≤ n) (d : ℕ) :
    graded (absorbers L n2 d) ⋆ₛ graded (Phi L 1 (by omega)) ≤
      slotPower (graded (J_i L n2)) ((d+1)/2) := by
  apply Submodule.map₂_le.mpr
  rintro _ ⟨z,hz,rfl⟩ _ ⟨x,hx,rfl⟩
  rw [sqMul_comm]
  exact (Submodule.mem_iInf _).mp hz ⟨x,hx⟩

theorem absorbsCells (L : Parent K n) (n2 : 2 ≤ n) {d : ℕ} (hd : d ≤ n) (v : Op K n d)
    (h : ∀ a, v.val * X a ∈ (quadForms K n n2)^((d+1)/2)) :
    phi L d hd v ∈ absorbers L n2 d := by
  apply (Submodule.mem_iInf _).mpr
  rintro ⟨_,q,rfl⟩
  rw [Submodule.mem_comap,LinearMap.comp_apply]
  rw [sqMul_comm,embed_phi,embed_phi,← slotMap_mul,← quadImage,← physicalPowers]
  refine ⟨_,?_,rfl⟩
  obtain ⟨c,rfl⟩ := firstSymbol_surj q
  simp only [firstSymbol,linear_apply,mul_sum,mul_smul_comm]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (h a)

end PermExit1.F3
