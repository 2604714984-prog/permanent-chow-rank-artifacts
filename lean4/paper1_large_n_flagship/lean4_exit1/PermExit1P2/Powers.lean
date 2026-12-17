module

public import PermExit1P2.Comparison

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

open Module Submodule
universe u
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n}

variable {A : LocalInput I L n2} {η : ℝ}

/-- 前驱给出齐次幂及其相乘等式。每步输出仍取同一 Y 的整像。 -/
structure QuadraticTower (A : LocalInput I L n2) where
  powerJ : ∀ j, Space K n (2*j)
  layer : ∀ (_Y : Space K n A.s) j, Space K n (A.s+2*j)
  product : ∀ Y j, layer Y j = map₂ (I.mul (2*j) A.s) (powerJ j) Y
  first : ∀ Y, dim (layer Y 1) = dim (A.image Y)
  step : ∀ Y j, dim (layer Y (j+1)) = dim (A.image (layer Y j))

theorem iteratedUpper (B : Maximizer A η) (hη : 0 ≤ η) (Q : QuadraticTower A)
    (k : ℕ) : dim (Q.layer B.Y (k+1)) ≤
      ((1+η)*layerRatio n A.s 2)^k * dim (A.image B.Y) := by
  induction k with
  | zero => rw [Q.first,pow_zero,one_mul]
  | succ k ih =>
    have a := B.iterate (2*(k+1)) (Q.powerJ (k+1))
    rw [← Q.product] at a
    rw [Q.step, pow_succ',mul_assoc]
    exact a.trans (mul_le_mul_of_nonneg_left ih (by unfold layerRatio;positivity))

theorem highImageDensity (B : Maximizer A η) (hη : 0 ≤ η) (Q : QuadraticTower A)
    (q : ℕ) (hq : 0 < q) (subspace : Space K n (A.s+2*q))
    (h : subspace ≤ Q.layer B.Y q) :
    density subspace ≤ (1+η)^(q-1)*layerRatio n A.s 2^q/layerRatio n A.s (2*q)*
      density (A.image B.Y) := by
  have hc : 0 < (n.choose A.s:ℝ) :=
    by exact_mod_cast Nat.choose_pos (show A.s ≤ n by have := A.valid.1;omega)
  have h₂ : 0 < (n.choose (A.s+2):ℝ) := by exact_mod_cast Nat.choose_pos A.valid.1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  unfold density
  apply le_trans (div_le_div_of_nonneg_right
    ((dim_mono h).trans (iteratedUpper B hη Q k)) (by positivity))
  apply le_of_eq
  simp only [Nat.succ_sub_one,mul_pow,pow_succ,layerRatio]
  field_simp

omit [CharZero K] in
theorem degreeSeparation {s : ℕ} {V : Space K n s} (W : Space K n s) (inc : W ≤ V)
    {α : Type u} [AddCommGroup α] [Module K α]
    (test : α →ₗ[K] Layer K n s) (image : LinearMap.range test = V) :
    W = V ↔ W.comap test = ⊤ := by
  rw [eq_top_iff,← map_le_iff_le_comap,Submodule.map_top,image]
  exact ⟨fun h => h.ge,fun h => le_antisymm inc h⟩

/-- 纯删以后，在同一二次空间上选择新的例外集合。 -/
theorem exceptionChoice {α : Type} [DecidableEq α] (sites : Finset α)
    (rank : Finset α → ℝ) (residual : Finset α → Finset α → ℝ)
    {d t : ℝ} (atEmpty : rank ∅ = 0) (lower : ∀ S ⊆ sites, d*S.card-t ≤ rank S)
    (projection : ∀ H ⊆ sites, ∀ S ⊆ sites, Disjoint H S →
      rank (H ∪ S) ≤ rank H + residual H S) :
    ∃ H ⊆ sites, d*H.card ≤ 2*t ∧ ∀ S ⊆ sites, Disjoint H S → d*S.card/2 ≤ residual H S := by
  let f := fun H : Finset α => d*H.card/2-rank H
  obtain ⟨H,hH,hm⟩ := sites.powerset.exists_max_image f ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have hs := mem_powerset.mp hH
  refine ⟨H,hs,?_,?_⟩
  · have g := hm ∅ (mem_powerset.mpr (empty_subset _))
    simp only [f,atEmpty,card_empty,Nat.cast_zero] at g
    linarith [lower H hs]
  intro S hS hd
  have g := hm (H ∪ S) (mem_powerset.mpr (union_subset hs hS))
  unfold f at g
  rw [card_union_of_disjoint hd,Nat.cast_add] at g
  linarith [projection H hs S hS hd]

theorem highWeightScale {n b d : ℕ} {src : P2NumericInterface} {c : ℝ}
    (a : HighScale src n b c d) :
    1 < (a.constants.k:ℝ)/2-(((b:ℝ)+1)*d+1)*a.constants.cut := by
  have g : 2*(((b:ℝ)+1)*d+1)*a.constants.cut+2 < a.constants.k := by
    exact_mod_cast a.order.2.2
  linarith
