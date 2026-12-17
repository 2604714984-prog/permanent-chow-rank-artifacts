module

public import PermExit1.F4Full
public import Mathlib.Combinatorics.Colex

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable {j : ℕ}

def pivots (V : Submodule K (Layer K (Fin n) j)) : Finset (Sub (Fin n) j) := by
  classical
  exact univ.filter fun S => ∃ x ∈ V, x S ≠ 0 ∧ ∀ U : Sub (Fin n) j,
    toColex U.val < toColex S.val → x U = 0

theorem pivot_iff (V : Submodule K (Layer K (Fin n) j)) (S : Sub (Fin n) j) :
    S ∈ pivots V ↔ ∃ x ∈ V, x S ≠ 0 ∧ ∀ U : Sub (Fin n) j,
      toColex U.val < toColex S.val → x U = 0 := by
  classical
  simp [pivots]

theorem pivot_count (V : Submodule K (Layer K (Fin n) j)) :
    (pivots V).card = finrank K V := by
  classical
  by_cases he : V = ⊥
  · subst V; simp [pivots]
  let P := univ.filter fun S : Sub (Fin n) j => ∃ x ∈ V, x S ≠ 0
  have hp : P.Nonempty := by
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
    obtain ⟨S,hS⟩ := Function.ne_iff.mp hne
    exact ⟨S,mem_filter.mpr ⟨mem_univ _,x,hx,hS⟩⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image P (fun S => toColex S.val) hp
  obtain ⟨x,hx,hne⟩ := (mem_filter.mp hs).2
  have hm (U : Sub (Fin n) j) (h : toColex U.val < toColex S.val) : x U = 0 :=
    by_contra fun h' => (not_le.mpr h) (hmin U (mem_filter.mpr ⟨mem_univ _,x,hx,h'⟩))
  have hS := (pivot_iff V S).mpr ⟨x,hx,hne,hm⟩
  let f : Layer K (Fin n) j →ₗ[K] K := LinearMap.proj S
  let W := V ⊓ ker f
  have hw : 1 + finrank K W = finrank K V := by
    have sur : Function.Surjective (f.domRestrict V) := by
      intro a
      exact ⟨(a / x S) • (⟨x,hx⟩ : V),show a / x S * x S = a from div_mul_cancel₀ a hne⟩
    have e := restrict_rank_add f V
    rw [rk,range_eq_top.mpr sur,finrank_top,Module.finrank_self] at e
    exact e
  have eq : pivots W = (pivots V).erase S := by
    ext U
    rw [mem_erase,pivot_iff,pivot_iff]
    constructor
    · rintro ⟨y,hy,hn,hl⟩
      exact ⟨fun e => hn (e.symm ▸ (show y S = 0 from hy.2)), y,hy.1,hn,hl⟩
    · rintro ⟨ne,y,hy,hn,hl⟩
      have le := hmin U (mem_filter.mpr ⟨mem_univ _,y,hy,hn⟩)
      exact ⟨y,⟨hy,hl S (lt_of_le_of_ne le fun e => ne
        (Subtype.ext (toColex.injective e.symm)))⟩,hn,hl⟩
  have ih := pivot_count W
  rw [eq,card_erase_of_mem hS] at ih
  have := card_pos.mpr ⟨_,hS⟩
  omega
termination_by finrank K V
decreasing_by exact (show finrank K W < finrank K V by omega)

def shadow (F : Finset (Sub (Fin n) j)) :=
  univ.filter fun U : Sub (Fin n) (j+2) => ∃ S ∈ F, S.val ⊆ U.val

theorem pivot_shadow (V : Submodule K (Layer K (Fin n) j))
    (W : Submodule K (Layer K (Fin n) (j+2)))
    (mul : ∀ x ∈ V, ∀ y : Layer K (Fin n) 2, layerMul x y ∈ W) :
    shadow (pivots V) ⊆ pivots W := by
  intro U hu
  obtain ⟨S,hs,hsub⟩ := (mem_filter.mp hu).2
  obtain ⟨x,hx,hne,hl⟩ := (pivot_iff V S).mp hs
  let A : Sub (Fin n) 2 := ⟨U.val \ S.val, by rw [card_sdiff_of_subset hsub,U.property,S.property];omega⟩
  have ha : A.val ⊆ U.val := sdiff_subset
  have he : U.val \ A.val = S.val := Finset.sdiff_sdiff_eq_self hsub
  let y : Layer K (Fin n) 2 := Pi.single A (1 : K)
  have eq (R : Sub (Fin n) (j+2)) : layerMul x y R =
      if A.val ⊆ R.val then embedLayer x (R.val \ A.val) else 0 := by
    change sqMul (embedLayer x) (embedLayer y) R.val = _
    rw [sqMul_comm,embed_single,sqMul_unit_apply]
  apply (pivot_iff W U).mpr
  refine ⟨_,mul x hx y,by rw [eq,ite_eq_left ha,he,embedLayer_sub]; exact hne,?_⟩
  intro R hr
  rw [eq]
  split
  · rename_i h
    have hh := (Colex.toColex_sdiff_lt_toColex_sdiff h ha).mpr hr
    rw [he] at hh
    have hc : (R.val \ A.val).card = j := by rw [card_sdiff_of_subset h,R.property,A.property];omega
    rw [embedLayer_apply,dite_eq_left hc]
    exact hl _ hh
  · rfl

def DoubleShadow (n : ℕ) : Prop :=
  ∀ j, j+2 ≤ n → ∀ F : Finset (Sub (Fin n) j),
    F.card * (n-j).choose 2 ≤ (shadow F).card * (j+2).choose 2 ∧
    (F.card * (n-j).choose 2 = (shadow F).card * (j+2).choose 2 → F = ∅ ∨ F = univ)

theorem strictArrow [CharZero K] (f3 : DoubleShadow n)
    (L : ι → Parent K n) (n3 : 3 ≤ n) (D : Finset ι) (hD : Full L n3 D)
    (j : ℕ) (hj : j+2 ≤ n) (π : Fin D.card ≃ ↥D) (t : Fin D.card) :
    let v := vInc L (by omega) (prior π t) (π t) j (by omega)
    let b := bInc L (by omega) (prior π t) (π t) (j+2) hj
    n.choose (j+2)*v ≤ n.choose j*b ∧
    (n.choose (j+2)*v = n.choose j*b → v = 0 ∨ v = n.choose j) := by
  intro v b
  let i := (π t).val
  let A := ordinary L (by omega)
  let V := lift (L i) j (by omega) .inSide (Vij A (prior π t) i j (by omega))
  let W := lift (L i) (j+2) hj .inSide (Nij A (prior π t) i (j+2) hj)
  have hi := hD i (π t).property
  have hv : (pivots V).card = v := by
    rw [pivot_count,preimageLift,root,no_rad hi.1,finrank_bot,add_zero]; rfl
  have hw : (pivots W).card = b := by
    rw [pivot_count,preimageLift,root,no_rad hi.1,finrank_bot,add_zero]; rfl
  have hs : (shadow (pivots V)).card ≤ b := by
    rw [← hw]
    apply card_le_card
    apply pivot_shadow
    intro x hx y
    exact multiplyLift_readings A (prior π t) i j (by omega) hj (by change j ≤ n;omega) hj
      .inSide x hx y (by rw [hi.2];trivial)
  obtain ⟨le,eq⟩ := f3 j hj (pivots V)
  have hk : n.choose (j+2) * (j+2).choose 2 = n.choose j * (n-j).choose 2 := by
    have he := Nat.choose_mul (n := n) (show j ≤ j+2 by omega)
    rw [← Nat.choose_symm (show j ≤ j+2 by omega)] at he
    simpa using he
  rw [hv] at le
  have hl := le.trans (Nat.mul_le_mul_right _ hs)
  have hc := Nat.choose_pos (show 2 ≤ j+2 by omega)
  constructor
  · apply le_of_mul_le_mul_right _ hc
    rw [mul_right_comm,hk,mul_assoc,mul_comm _ v, mul_assoc]
    exact Nat.mul_le_mul_left _ hl
  · intro he
    have e : v * (n-j).choose 2 = b * (j+2).choose 2 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (show j ≤ n by omega))
      rw [← mul_assoc,mul_right_comm,← hk,mul_right_comm,he,mul_assoc]
    rcases eq (by rw [hv];exact le_antisymm le (e ▸ Nat.mul_le_mul_right _ hs)) with h|h
    · left; rw [← hv,h,card_empty]
    · right; rw [← hv,h]; simp [Sub]

end PermExit1.F4_0
