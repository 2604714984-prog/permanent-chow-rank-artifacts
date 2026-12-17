module

public import PermExit1P2.TinyBoard
public import PermExit1P2.Slices

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] [CharZero K] {n s j : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n} {A : LocalInput I L n2} {B : StrictMax A}

namespace Tiny

/-- 只取标号代数中零次幺元、一次生成，以及一、二次的结合律。 -/
structure AlgebraLaws (A : LocalInput I L n2) : Prop where
  unit : ∀ Y : Space K n A.s, map₂ (I.mul 0 A.s) (I.phi L 0) Y = Y
  next : ∀ j, map₂ (I.mul 1 j) A.X (I.phi L j) = I.phi L (j+1)
  one : ∀ j (R : Space K n j) (Y : Space K n A.s),
    map₂ (I.mul 1 (A.s+j)) A.X (map₂ (I.mul j A.s) R Y) =
      map₂ (I.mul (j+1) A.s) (map₂ (I.mul 1 j) A.X R) Y
  two : ∀ j (R : Space K n j) (Y : Space K n A.s),
    A.image (map₂ (I.mul j A.s) R Y) = map₂ (I.mul (j+2) A.s) (A.image R) Y

theorem pieces (h : AlgebraLaws A) (B : StrictMax A) (j : ℕ) :
    powerPiece A B j = map₂ (I.mul j A.s) (I.phi L j) B.Y.Y := by
  induction j with
  | zero => rw [powerPiece,h.unit]
  | succ j ih => rw [powerPiece,ih,h.one,h.next]

theorem image (h : AlgebraLaws A) (B : StrictMax A)
    (e : A.image (I.phi L j) = I.phi L (j+2)) :
    A.image (powerPiece A B j)=powerPiece A B (j+2) := by
  rw [pieces h B j,pieces h B (j+2),h.two,e]

omit [CharZero K] in
theorem spanCap (f : Layer K n 1 →ₗ[K] Layer K n s →ₗ[K] Layer K n (s+1))
    (Y : Space K n s) (S : Finset (Layer K n 1)) :
    dim (map₂ f (span K (↑S : Set (Layer K n 1))) Y) ≤ S.card*dim Y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [map₂_bot_left,dim]
  | @insert x S hx ih =>
    let E := map₂ f (span K (↑S : Set (Layer K n 1))) Y
    have e : dim E ≤ S.card*dim Y := ih
    rw [coe_insert,span_insert,map₂_sup_left,map₂_span_singleton_eq_map,
      card_insert_of_notMem hx,Nat.cast_succ]
    have u : 0 ≤ dim (Y ⊓ E.comap (f x)) := by unfold dim;positivity
    change dim (Y.map (f x) ⊔ E) ≤ _
    linarith only [incrementRank (f x) Y E,e,u]

theorem dimCap (B : StrictMax A) (j : ℕ) :
    dim (powerPiece A B (j+1)) ≤ n*dim (powerPiece A B j) := by
  classical
  let V := Layer K n 1
  let b := Module.finBasis K V
  let S := univ.image (fun i => b i)
  have g : span K (↑S : Set V) = ⊤ := by simp [S]
  have k : S.card ≤ n := by
    have e := card_image_le (s:=univ) (f:=fun i => b i)
    rw [card_univ,Fintype.card_fin] at e
    apply e.trans
    have u := layerCap (⊤ : Space K n 1)
    rw [Nat.choose_one_right,dim,finrank_top] at u
    exact_mod_cast u
  rw [powerPiece]
  apply (dim_mono (map₂_le_map₂ (show A.X ≤ span K (↑S : Set V) by rw [g];exact le_top) le_rfl)).trans
  apply (spanCap _ _ S).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast k) (by unfold dim;positivity)

