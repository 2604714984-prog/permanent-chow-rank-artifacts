module
public import PermAllN.Wave93.IdealPower

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

def squareIdeal (L : I → Parent K n) (j : ℕ) :=
  (Submodule.comap (opSpace K n (j+2+2)).subtype
    ((ann K n ^ 2).restrictScalars K)).map (joint L (j+2+2))

theorem squareIdeal_pack (L : I → Parent K n) (j : ℕ) :
    (squareIdeal L j).map (pack K I n (j+2+2)) = trueF L j 2 := by
  ext x
  constructor
  · rintro ⟨_,⟨D,hD,rfl⟩,rfl⟩
    exact ⟨D.val,⟨D.property,hD⟩,raw_pack L D⟩
  · rintro ⟨D,hD,rfl⟩
    let p : Op K n (j+2+2) := ⟨D,hD.1⟩
    exact ⟨_,⟨p,hD.2,rfl⟩,(raw_pack L p).symm⟩

variable [Fintype I]

theorem ideal_double_arrow (L : I → Parent K n) (q : J K n 2) (j : ℕ)
    (hg : ∀ i, Good (slotMap (L i) q.val.val)) (hj : 2*(j+2)+2 ≤ n) :
    let f := jointStep L q.val j
    let g := jointStep L q.val (j+2)
    let B := squareIdeal L j
    let E := LinearMap.range (g.comp f)
    let R := (W L (j+2)).map g
    let o₂ := diff (B ⊔ E) E
    let i₂ := diff (B ⊓ E) ((W L j).map (g.comp f))
    let t₂ := diff (B ⊓ R) ((M L (j+2)).map g)
    let z₂ := diff (M L (j+2+2)) (B ⊔ R)
    paid L (j+2) + paid L (j+2+2) + t₂ = o₂ + i₂ + z₂ := by
  refine double_arrow_between L q j hg hj _ ?_ ?_
  · rintro _ ⟨_,⟨D,rfl⟩,rfl⟩
    refine ⟨mulOp D.val q.val,?_,(jointStep_mul L q.val D.val).symm⟩
    change D.val.val * q.val.val ∈ ann K n ^ 2
    rw [pow_two]
    exact Ideal.mul_mem_mul (show D.val.val ∈ ann K n from D.property)
      (show q.val.val ∈ ann K n from q.property)
  · rintro _ ⟨D,hD,rfl⟩
    have e : D.val ∈ ann K n ^ 2 := hD
    have f : ann K n ^ 2 ≤ ann K n := Ideal.pow_le_self (by decide)
    exact ⟨⟨D,f e⟩,rfl⟩

end PermAllN.Wave93
