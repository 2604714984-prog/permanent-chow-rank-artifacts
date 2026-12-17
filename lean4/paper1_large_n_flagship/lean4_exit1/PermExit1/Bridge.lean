module

public import PermExit1.BridgeDiagram
public import PermExit1.BridgeScale
public import PermExit1.BridgeContact

/-! Two legs from one finite field of definition. -/
@[expose] public section
noncomputable section
namespace PermExit1.Bridge
open Module LinearMap

variable {F K : Type*} [Field F] [Field K] {D : Layout}

def equalReadings (Δ : FiniteDiagram K D) (Γ : FiniteDiagram ℂ D) : Prop :=
  ∀ (a b c : ℕ) (P : Matrix (Fin b) (Fin a) (Fin D.d))
    (Q : Matrix (Fin c) (Fin a) (Fin D.d)),
    profile (P.map Δ.coeff).mulVecLin (Q.map Δ.coeff).mulVecLin =
      profile (P.map Γ.coeff).mulVecLin (Q.map Γ.coeff).mulVecLin

theorem twoProfiles (Δ : FiniteDiagram F D) (ι : F →+* K) (σ : F →+* ℂ) :
    equalReadings (baseChange ι Δ) (baseChange σ Δ) := by
  intro a b c P Q
  exact (profileExt ι (P.map Δ.coeff) (Q.map Δ.coeff)).trans
    (profileExt σ (P.map Δ.coeff) (Q.map Δ.coeff)).symm

/-- All spaces on the named slots over the coefficient field are allowed. -/
def equalLayers (ι : F →+* K) (σ : F →+* ℂ) (n : ℕ) : Prop :=
  ∀ (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (j k : ℕ) (W : Space F n j) (Y : Space F n k),
    let U := scaled (weights a) (weights_ne ha) (ext σ W)
    let V := scaled (weights a) (weights_ne ha) (ext σ Y)
    finrank K (ext ι W) = finrank ℂ U ∧
    finrank K (ext ι Y) = finrank ℂ V ∧
    finrank K (product (ext ι W) (ext ι Y)) = finrank ℂ (product U V) ∧
    (∀ i, tau i (ext ι Y) = tau i V) ∧
    scaled (weights a) (weights_ne ha) (ext σ (product W Y)) = product U V

theorem twoLayers (ι : F →+* K) (σ : F →+* ℂ) (n : ℕ) : equalLayers ι σ n := by
  intro a ha j k W Y U V
  have hd {d : ℕ} (X : Space F n d) :
      finrank K (ext ι X) = finrank ℂ (scaled (weights a) (weights_ne ha) (ext σ X)) := by
    unfold scaled
    rw [LinearEquiv.finrank_map_eq, dimExt, dimExt]
  have hm : scaled (weights a) (weights_ne ha) (ext σ (product W Y)) = product U V := by
    rw [mulExt, scaleProduct]
  refine ⟨hd W,hd Y,?_,?_,hm⟩
  · rw [← hm, ← mulExt]
    exact hd _
  · intro i
    unfold V
    rw [scaledTau, tauExt, tauExt]

/-- No finiteness assumption on K. The same choice works for every degree and scaling. -/
theorem rankTransport [CharZero K] (Δ : FiniteDiagram K D) (n : ℕ) :
    ∃ (S : Finset K) (Γ : FiniteDiagram (fieldOf S) D) (σ : fieldOf S →+* ℂ),
      baseChange (fieldOf S).subtype Γ = Δ ∧ Function.Injective σ ∧
      sameTests Δ (baseChange σ Γ) ∧ equalReadings Δ (baseChange σ Γ) ∧
      equalLayers (fieldOf S).subtype σ n := by
  obtain ⟨S,Γ,rfl,_⟩ := descentWitness Δ
  obtain ⟨σ,hi⟩ := embedFinite S
  refine ⟨S,Γ,σ,rfl,hi,?_,twoProfiles Γ _ _,twoLayers _ _ n⟩
  exact fun p ↦ ((baseTests _ Γ p).symm.trans (baseTests σ Γ p))


theorem coordinates {r : ℕ} {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] (e : (Fin r → K) ≃ₗ[K] X) (f : X →ₗ[K] Y) :
    ∃ A : Matrix (Fin (rk f)) (Fin r) K, ∀ x, A.mulVecLin x = 0 ↔ f (e x) = 0 := by
  let b := (finBasis K (range f)).equivFun
  let g := b.toLinearMap.comp (f.rangeRestrict.comp e.toLinearMap)
  refine ⟨LinearMap.toMatrix' g,fun x ↦ ?_⟩
  change (LinearMap.toMatrix' g).mulVec x = 0 ↔ _
  rw [LinearMap.toMatrix'_mulVec]
  change b (f.rangeRestrict (e x)) = 0 ↔ _
  rw [b.map_eq_zero_iff]
  exact ⟨fun h ↦ congrArg Subtype.val h,fun h ↦ Subtype.ext h⟩

/-- Construct both matrices from actual readings over K.  Their two outputs may have
    different dimensions but their source basis and coefficient field are shared. -/
theorem physicalTransport [CharZero K] {n j : ℕ} {ι : Type*} {L : ι → Parent K n} {hn : 2 ≤ n}
    (a : EvalFamily L hn) (D : Finset ι) (hj : j ≤ n) :
    let B := readings a D j hj
    let C := targetRead a j hj
    let r := finrank K (a.columns j)
    ∃ (S : Finset K) (σ : fieldOf S →+* ℂ) (e : (Fin r → K) ≃ₗ[K] a.columns j)
      (P : Matrix (Fin (rk B)) (Fin r) (fieldOf S))
      (Q : Matrix (Fin (rk C)) (Fin r) (fieldOf S)),
      Function.Injective σ ∧
      (∀ x, (P.map (fieldOf S).subtype).mulVecLin x = 0 ↔ B (e x) = 0) ∧
      (∀ x, (Q.map (fieldOf S).subtype).mulVecLin x = 0 ↔ C (e x) = 0) ∧
      profile B C = profile (P.map σ).mulVecLin (Q.map σ).mulVecLin := by
  classical
  intro B C r
  let e := (finBasis K (a.columns j)).equivFun.symm
  obtain ⟨U,hU⟩ := coordinates e B
  obtain ⟨V,hV⟩ := coordinates e C
  let S := Finset.univ.image (fun t : Fin (rk B) × Fin r ↦ U t.1 t.2) ∪
    Finset.univ.image (fun t : Fin (rk C) × Fin r ↦ V t.1 t.2)
  let P : Matrix (Fin (rk B)) (Fin r) (fieldOf S) := Matrix.of fun i j ↦ ⟨U i j,
    Subfield.subset_closure (show U i j ∈ S from Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))⟩
  let Q : Matrix (Fin (rk C)) (Fin r) (fieldOf S) := Matrix.of fun i j ↦ ⟨V i j,
    Subfield.subset_closure (show V i j ∈ S from Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))⟩
  obtain ⟨σ,hi⟩ := embedFinite S
  refine ⟨S,σ,e,P,Q,hi,hU,hV,?_⟩
  exact (profilePresentation B C e U V hU hV).trans
    ((profileExt (fieldOf S).subtype P Q).trans (profileExt σ P Q).symm)

end PermExit1.Bridge
