module

public import PermExit1.BridgeLinear
public import PermExit1.Square
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.Basic.Complex.Basic

@[expose] public section
noncomputable section
namespace PermExit1.Bridge
open Module LinearMap Finset

variable {F E I J : Type*} [Field F] [Field E] (σ : F →+* E)

theorem extSpan (s : Set (I → F)) :
    ext σ (Submodule.span F s) = Submodule.span E ((fun x : I → F ↦ σ ∘ x) '' s) := by
  let W := Submodule.span E ((fun x : I → F ↦ σ ∘ x) '' s)
  refine le_antisymm (ext_le σ ?_) (Submodule.span_le.mpr ?_)
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span ⟨x,h,rfl⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [show σ ∘ (a + b) = σ ∘ a + σ ∘ b by ext; simp]
      exact W.add_mem ha hb
    | smul c x _ hx =>
      rw [show σ ∘ (c • x) = σ c • (σ ∘ x) by ext; simp]
      exact W.smul_mem _ hx
  · rintro _ ⟨x,hx,rfl⟩
    exact intoExt σ (Submodule.subset_span hx)

def select (F : Type*) [Field F] (r : J → I) : (I → F) →ₗ[F] (J → F) where
  toFun x := x ∘ r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem selectExt (r : J → I) (V : Submodule F (I → F)) :
    ext σ (V.map (select F r)) = (ext σ V).map (select E r) := by
  unfold ext
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  rfl

abbrev Space (F : Type*) [Field F] (n j : ℕ) := Submodule F (Layer F (Fin n) j)
variable {n j k : ℕ}

def product (W : Space F n j) (Y : Space F n k) : Space F n (j+k) :=
  Submodule.map₂ layerMul W Y

theorem mulScalar (u : Layer F (Fin n) j) (v : Layer F (Fin n) k) :
    σ ∘ layerMul u v = layerMul (σ ∘ u) (σ ∘ v) := by
  funext S
  change σ (sqMul (embedLayer u) (embedLayer v) S.val) =
    sqMul (embedLayer (σ ∘ u)) (embedLayer (σ ∘ v)) S.val
  simp only [sqMul_apply, map_sum, map_mul]
  apply sum_congr rfl
  intro T _
  simp [embedLayer_apply, apply_dite σ]

theorem mulExt (W : Space F n j) (Y : Space F n k) :
    ext σ (product W Y) = product (ext σ W) (ext σ Y) := by
  unfold product
  rw [Submodule.map₂_eq_span_image2, extSpan]
  simp only [ext, Submodule.map₂_span_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨_,hu,rfl⟩,_,⟨_,hv,rfl⟩,(mulScalar σ u v).symm⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨u,hu,v,hv,rfl⟩,mulScalar σ u v⟩

/-- Both coordinate ranks are taken on the very same space. -/
def tau (i : Fin n) (Y : Space F n j) :=
  finrank F (Y.map (select F (Subtype.val : {S : Sub (Fin n) j // i ∈ S.val} → _))) +
  finrank F (Y.map (select F (Subtype.val : {S : Sub (Fin n) j // i ∉ S.val} → _))) -
  finrank F Y

theorem tauExt (i : Fin n) (Y : Space F n j) : tau i (ext σ Y) = tau i Y := by
  unfold tau
  rw [← selectExt, ← selectExt, dimExt, dimExt, dimExt]

variable (w : Fin n → ℂ) (hw : ∀ i, w i ≠ 0)
include hw in
theorem weight_ne (S : Finset (Fin n)) : ∏ i ∈ S, w i ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ ↦ hw i

def diagonal (hw : ∀ i, w i ≠ 0) (t : I → Finset (Fin n)) : (I → ℂ) ≃ₗ[ℂ] (I → ℂ) where
  toFun u S := (∏ i ∈ t S, w i) * u S
  invFun v S := (∏ i ∈ t S, w i)⁻¹ * v S
  left_inv u := by funext S; exact inv_mul_cancel_left₀ (weight_ne w hw _) _
  right_inv u := by funext S; exact mul_inv_cancel_left₀ (weight_ne w hw _) _
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

abbrev scale (hw : ∀ i, w i ≠ 0) (j : ℕ) :=
  diagonal w hw (Subtype.val : Sub (Fin n) j → _)

def scaled (hw : ∀ i, w i ≠ 0) (V : Space ℂ n j) : Space ℂ n j :=
  V.map (scale w hw j).toLinearMap

theorem selectedDim (V : Space ℂ n j) (r : I → Sub (Fin n) j) :
    finrank ℂ ((scaled w hw V).map (select ℂ r)) = finrank ℂ (V.map (select ℂ r)) := by
  rw [← (diagonal w hw (Subtype.val ∘ r)).finrank_map_eq (V.map (select ℂ r)),
    ← Submodule.map_comp, scaled, ← Submodule.map_comp]
  rfl

theorem scaledTau (i : Fin n) (V : Space ℂ n j) : tau i (scaled w hw V) = tau i V := by
  simp only [tau, selectedDim, show finrank ℂ (scaled w hw V) = finrank ℂ V from
    (scale w hw j).finrank_map_eq V]

theorem scaleMul (x y : Sq ℂ (Fin n)) :
    diagonal w hw _root_.id (sqMul x y) = sqMul (diagonal w hw _root_.id x) (diagonal w hw _root_.id y) := by
  funext S
  change (∏ i ∈ S, w i) * sqMul x y S = _
  rw [sqMul_apply, mul_sum, sqMul_apply]
  apply sum_congr rfl
  intro T h
  change _ = ((∏ i ∈ T, w i) * x T) * ((∏ i ∈ S \ T, w i) * y (S \ T))
  rw [← prod_sdiff (mem_powerset.mp h) (f := w)]
  ring

theorem scaleEmbed (x : Layer ℂ (Fin n) j) :
    diagonal w hw _root_.id (embedLayer x) = embedLayer (scale w hw j x) := by
  funext S
  by_cases h : S.card = j
  · rw [show S = (⟨S,h⟩ : Sub (Fin n) j).val from rfl]
    change (∏ i ∈ S, w i) * embedLayer x S = _
    rw [embedLayer_apply, dite_eq_left h, embedLayer_sub]
    rfl
  · change (∏ i ∈ S, w i) * embedLayer x S = _
    rw [embedLayer_ne _ _ h, embedLayer_ne _ _ h, mul_zero]

theorem scaleProduct (W : Space ℂ n j) (Y : Space ℂ n k) :
    scaled w hw (product W Y) = product (scaled w hw W) (scaled w hw Y) := by
  unfold scaled product
  rw [Submodule.map_map₂, Submodule.map₂_map_map]
  congr 1
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change scale w hw _ (layerMul u v) = layerMul (scale w hw _ u) (scale w hw _ v)
  apply embedLayer_injective
  rw [← scaleEmbed, embedLayer_layerMul, scaleMul, scaleEmbed, scaleEmbed, embedLayer_layerMul]

abbrev Away (i : Fin n) := {S : Finset (Fin n) // i ∉ S}

def emptyAt (i : Fin n) := select ℂ (Subtype.val : Away i → _)
def stripAt (i : Fin n) := select ℂ (fun S : Away i ↦ insert i S.val)

def weights (a : Fin n → ℝ) := fun i ↦ (a i : ℂ)
theorem weights_ne {a : Fin n → ℝ} (h : ∀ i, 0 < a i) : ∀ i, weights a i ≠ 0 :=
  fun i ↦ Complex.ofReal_ne_zero.mpr (h i).ne'

/-- An algebra automorphism for B1 convolution, with the same weights on both factors. -/
theorem diagScaleEquiv (a : Fin n → ℝ) (pos : ∀ i, 0 < a i) :
    let z := weights a
    let h := weights_ne pos
    ∃ Λ : Sq ℂ (Fin n) ≃ₗ[ℂ] Sq ℂ (Fin n),
      (∀ S, Λ (unit ℂ S) = (∏ i ∈ S, z i) • unit ℂ S) ∧
      Λ (unit ℂ ∅) = unit ℂ ∅ ∧
      (∀ u v, Λ (sqMul u v) = sqMul (Λ u) (Λ v)) ∧
      (∀ d (u : Layer ℂ (Fin n) d), Λ (embedLayer u) = embedLayer (scale z h d u)) ∧
      (∀ d e (W : Space ℂ n d) (Y : Space ℂ n e),
        finrank ℂ (product (scaled z h W) (scaled z h Y)) = finrank ℂ (product W Y)) ∧
      (∀ d (Y : Space ℂ n d) i, tau i (scaled z h Y) = tau i Y) ∧
      ∀ (i : Fin n) (x : Sq ℂ (Fin n)),
        let rest := diagonal z h (Subtype.val : Away i → _)
        emptyAt i (Λ x) = rest (emptyAt i x) ∧
        stripAt i (Λ x) = z i • rest (stripAt i x) := by
  intro z h
  have hu (S : Finset (Fin n)) :
      diagonal z h _root_.id (unit ℂ S) = (∏ i ∈ S, z i) • unit ℂ S := by
    funext T
    change (∏ i ∈ T, z i) * unit ℂ S T = (∏ i ∈ S, z i) * unit ℂ S T
    by_cases he : T = S <;> simp [unit, he]
  refine ⟨diagonal z h _root_.id, hu, by simp [hu], scaleMul z h, fun _ ↦ scaleEmbed z h,
    ?_, fun _ Y i ↦ scaledTau z h i Y, ?_⟩
  · intro d e W Y
    rw [← scaleProduct]
    exact (scale z h _).finrank_map_eq _
  · intro i x
    refine ⟨rfl, ?_⟩
    funext S
    change (∏ j ∈ insert i S.val, z j) * x (insert i S.val) =
      z i * ((∏ j ∈ S.val, z j) * x (insert i S.val))
    rw [prod_insert S.property, mul_assoc]

end PermExit1.Bridge
