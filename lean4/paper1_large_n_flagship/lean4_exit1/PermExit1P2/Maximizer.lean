module

public import PermExit1P2.Linear

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

open Module Submodule
universe u
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n}

structure Maximizer (A : LocalInput I L n2) (η : ℝ) where
  Y : Space K n A.s
  sub : Y ≤ A.Y_in
  optimal : ∀ U ≤ A.Y_in, A.score η U ≤ A.score η Y

theorem Maximizer.increment {A : LocalInput I L n2} {η : ℝ} (B : Maximizer A η)
    (U : Space K n A.s) (hU : U ≤ B.Y) :
    dim (A.image B.Y) - dim (A.image U) ≤
    (1+η)*layerRatio n A.s 2*(dim B.Y-dim U) := by
  have hc : 0 < (n.choose A.s:ℝ) := by
    exact_mod_cast Nat.choose_pos (show A.s ≤ n by have := A.valid.1; omega)
  have hd : 0 < (n.choose (A.s+2):ℝ) := by exact_mod_cast Nat.choose_pos A.valid.1
  have h := B.optimal U (hU.trans B.sub)
  unfold LocalInput.score density at h
  unfold layerRatio
  field_simp at h ⊢
  linarith

theorem Maximizer.iterate {A : LocalInput I L n2} {η : ℝ} (B : Maximizer A η)
    (k : ℕ) (R : Space K n k) :
    dim (A.image (map₂ (I.mul k A.s) R B.Y)) ≤
      (1+η)*layerRatio n A.s 2 * dim (map₂ (I.mul k A.s) R B.Y) := by
  classical
  obtain ⟨S,hS⟩ := (isNoetherian_def.mp (inferInstance : IsNoetherian K (Layer K n k))) R
  rw [← hS]
  clear hS R
  induction S using Finset.induction_on with
  | empty =>
    have h₀ : span K (↑(∅ : Finset (Layer K n k)) : Set (Layer K n k)) = ⊥ := by
      rw [Finset.coe_empty, Submodule.span_empty]
    unfold LocalInput.image
    rw [h₀, map₂_bot_left, map₂_bot_right]
    simp [dim]
  | @insert a S _ ih =>
    let E := map₂ (I.mul k A.s) (span K (↑S : Set (Layer K n k))) B.Y
    let f := I.mul k A.s a
    let g := I.post k A.s a
    let U := B.Y ⊓ E.comap f
    have he : U.map f ≤ E := map_le_iff_le_comap.mpr inf_le_right
    have hg : (A.image U).map g ≤ A.image E := by
      unfold LocalInput.image g
      rw [← I.commute]
      exact map₂_le_map₂_right he
    have hu : A.image U ≤ A.image B.Y ⊓ (A.image E).comap g :=
      le_inf (map₂_le_map₂_right inf_le_left) (map_le_iff_le_comap.mp hg)
    have hi : dim (A.image E) ≤ (1+η)*layerRatio n A.s 2*dim E := ih
    have hs : A.image (B.Y.map f ⊔ E) = (A.image B.Y).map g ⊔ A.image E := by
      unfold LocalInput.image f g
      rw [map₂_sup_right,I.commute]
    rw [coe_insert, span_insert, map₂_sup_left, map₂_span_singleton_eq_map]
    change dim (A.image (B.Y.map f ⊔ E)) ≤ (1+η)*layerRatio n A.s 2*dim (B.Y.map f ⊔ E)
    rw [hs]
    have h := B.increment U inf_le_left
    have hx : dim (B.Y.map f ⊔ E) - dim E = dim B.Y - dim U := incrementRank f B.Y E
    rw [← hx] at h
    linarith only [hi,h,incrementRank g (A.image B.Y) (A.image E), dim_mono hu]

theorem maximizer (A : LocalInput I L n2) (η : ℝ) :
    ∃ B : Maximizer A η, ∀ k, A.s+k+2 ≤ n → ∀ R : Space K n k,
      dim (A.image (map₂ (I.mul k A.s) R B.Y)) ≤
        (1+η)*layerRatio n A.s 2*dim (map₂ (I.mul k A.s) R B.Y) := by
  obtain ⟨Y,hY,h⟩ := existsMaxPair A.Y_in (fun U => A.image U)
    ((1+η)/(n.choose A.s:ℝ)) (1/(n.choose (A.s+2):ℝ))
  have opt : ∀ U ≤ A.Y_in, A.score η U ≤ A.score η Y := by
    intro U hU
    unfold LocalInput.score density
    convert h U hU using 1 <;> ring
  let B : Maximizer A η := ⟨Y,hY,opt⟩
  exact ⟨B, fun k _ => B.iterate k⟩

def slotSpan (L : Parent K n) (S : Finset (Fin n)) :=
  span K (L '' (S : Set (Fin n)))

def nullity (L : Parent K n) (S : Finset (Fin n)) : ℝ :=
  (S.card:ℝ) - dim (slotSpan L S)

def bernWeight (p : ℝ) (S : Finset (Fin n)) :=
  p^S.card * (1-p)^(n-S.card)

def Test2 (L : Parent K n) :=
  ∑ S : Finset (Fin n), bernWeight (49/100) S * (2:ℝ)^(-nullity L S) ≤
    ((n:ℝ)+1)^(-14:ℤ)

structure StrictMax (A : LocalInput I L n2) : Type u where
  fail : ¬Test2 L
  small : A.B < power n (-1) 8
  cap : density A.Y_in ≤ 3/4
  Y : Maximizer A ((n:ℝ)^(-2:ℤ))
  strict : A.B/(n:ℝ)^2 < A.score ((n:ℝ)^(-2:ℤ)) Y.Y

theorem LocalInput.headNonneg (A : LocalInput I L n2) : 0 ≤ A.B := by
  unfold LocalInput.B
  apply sum_nonneg
  intro i _
  dsimp only [dim]
  positivity

theorem StrictMax.tinyStart {A : LocalInput I L n2} (B : StrictMax A) :
    0 < density B.Y.Y ∧ density B.Y.Y ≤ 3/4 ∧
    A.B*(n:ℝ)^(-100:ℤ) ≤ 2*density B.Y.Y*(n:ℝ)^(-98:ℤ) := by
  have h := B.strict
  unfold LocalInput.score at h
  have hn : (2:ℝ) ≤ n := by exact_mod_cast n2
  have hn' : (0:ℝ) < n := by linarith
  have hz : 0 ≤ density (A.image B.Y.Y) := by unfold density dim; positivity
  have hy : 0 ≤ density B.Y.Y := by unfold density dim; positivity
  have hh := A.headNonneg
  have hc : density B.Y.Y ≤ density A.Y_in :=
    div_le_div_of_nonneg_right (dim_mono B.Y.sub) (by positivity)
  generalize B.Y.Y = Y at h hz hy hc ⊢
  rw [zpow_neg, zpow_ofNat] at h
  have hu : ((n:ℝ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have ha : A.B/(n:ℝ)^2 < 2*density Y := by
    nlinarith only [h,hz,mul_le_mul_of_nonneg_right hu hy]
  have hp := lt_of_le_of_lt (by positivity : 0 ≤ A.B/(n:ℝ)^2) ha
  refine ⟨by linarith, hc.trans B.cap, ?_⟩
  rw [zpow_neg,zpow_neg,zpow_ofNat,zpow_ofNat,← div_eq_mul_inv,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have a := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp ha
  convert mul_le_mul_of_nonneg_right a.le (by positivity : 0 ≤ (n:ℝ)^98) using 1
  ring
