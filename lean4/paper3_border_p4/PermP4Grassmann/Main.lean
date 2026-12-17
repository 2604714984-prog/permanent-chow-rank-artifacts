module

public import PermP4Grassmann.GrassmannClosed
public import PermP4Grassmann.ProjectedRank
public import PermP4Grassmann.SymmetricSquare
public import PermP4Grassmann.Glynn
public import PermP4Grassmann.Tensor
public import Mathlib.Algebra.Order.Floor.Div

/-! Theorem 1 and Corollary 1. The field extensions in the lower bounds
come from specialization, with no algebraic closedness hypothesis. -/
@[expose] public section
noncomputable section
namespace PermP4Grassmann
open Matrix MvPolynomial Finset

variable {K L : Type*} [Field K] [Field L] {n m : ℕ}

/-- The explicit weights do not change the unweighted product rank. -/
theorem ordinary_iff_products (hn : 0 < n) :
    Ordinary K n m ↔
      ∃ r ≤ m, ∃ p : Fin r → Parent K n, ∑ i, ∏ j, linear (p i j) = target K n := by
  constructor
  · rintro ⟨r,hr,T,_,ht⟩
    let q : Fin n := ⟨0,hn⟩
    let a (i : Fin r) (j : Fin n) := if j = q then T.w i else 1
    let p (i : Fin r) (j : Fin n) (x : Cell n) := a i j * T.L i j x
    have e (i : Fin r) (j : Fin n) : linear (p i j) = C (a i j) * linear (T.L i j) := by
      simp only [linear,p,map_mul,mul_sum,mul_assoc]
    refine ⟨r,hr,p,?_⟩
    rw [← ht, tableValue]
    apply sum_congr rfl
    intro i _
    simp only [e,prod_mul_distrib,← map_prod,term]
    simp [a]
  · rintro ⟨r,hr,p,hp⟩
    exact ⟨r,hr,⟨fun _ => 1,p⟩,by simp,by simpa [tableValue,term] using hp⟩

theorem column_scalar_extension (φ : K →+* L) (h : ColumnOrdinary K n m) :
    ColumnOrdinary L n m := by
  obtain ⟨r,hr,T,hT,ht⟩ := h
  refine ⟨r,hr,extendTable φ T,?_,by rw [extend_value,ht,extend_target]⟩
  intro _ i j g hg
  simp [extendTable,hT rfl i j g hg]

variable [CharZero K] [CharZero L]

theorem not_border_three (L : Type*) [Field L] [CharZero L] : ¬ Border L 3 3 := by
  intro h
  obtain ⟨k,instK,instC,φ,B,hd,hr⟩ := grassmann_three_plane h
  rw [extend_target, target_three_plane B hd] at hr
  exact (by decide : ¬ 9 ≤ 6) hr

theorem not_border_four (L : Type*) [Field L] [CharZero L] : ¬ Border L 4 7 := by
  intro h
  obtain ⟨k,instK,instC,φ,A,B,ha,hb,hr⟩ := grassmann_four_planes h
  rw [extend_target] at hr
  exact (by decide : ¬ 34 ≤ 30) ((target_four_planes A B ha hb).trans hr)

omit [CharZero L] in
theorem ranks_of_obstruction (φ : K →+* L) (hn : 2 ≤ n)
    (h : ¬ Border L n (2^(n-1) - 1)) :
    AtRank (Border L n) (2^(n-1)) ∧ AtRank (Ordinary K n) (2^(n-1)) ∧
    AtRank (ColumnBorder L n) (2^(n-1)) ∧ AtRank (ColumnOrdinary K n) (2^(n-1)) := by
  have lb (r) (hr : Border L n r) : 2^(n-1) ≤ r := by
    by_contra! ht
    exact h (border_mono (by omega) hr)
  have hc := column_upper K hn
  have ht : ColumnBorder L n (2^(n-1)) := subset_closed _ (column_scalar_extension φ hc)
  have ho (r) (hr : Ordinary K n r) := lb r (ordinary_border (scalar_extension φ hr))
  exact ⟨⟨tensor_border ht,lb⟩, ⟨column_embedding hc,ho⟩,
    ⟨ht,fun r hr => lb r (tensor_border hr)⟩, ⟨hc,fun r hr => ho r (column_embedding hr)⟩⟩

theorem p3_border_eq_4 (φ : K →+* L) :
    AtRank (Border L 3) 4 ∧ AtRank (Ordinary K 3) 4 ∧
    AtRank (ColumnBorder L 3) 4 ∧ AtRank (ColumnOrdinary K 3) 4 :=
  ranks_of_obstruction φ (by decide : 2 ≤ 3) (not_border_three L)

theorem p4_border_eq_8 (φ : K →+* L) :
    AtRank (Border L 4) 8 ∧ AtRank (Ordinary K 4) 8 ∧
    AtRank (ColumnBorder L 4) 8 ∧ AtRank (ColumnOrdinary K 4) 8 :=
  ranks_of_obstruction φ (by decide : 2 ≤ 4) (not_border_four L)

/-- Corollary in tensor coordinates before applying the embedding. -/
theorem tensor_ranks (φ : K →+* L) :
    (AtRank (TensorBorder L 3) 4 ∧ AtRank (TensorOrdinary K 3) 4) ∧
    (AtRank (TensorBorder L 4) 8 ∧ AtRank (TensorOrdinary K 4) 8) := by
  have conv (n r : ℕ) (hn : 0 < n)
      (h : AtRank (ColumnBorder L n) r ∧ AtRank (ColumnOrdinary K n) r) :
      AtRank (TensorBorder L n) r ∧ AtRank (TensorOrdinary K n) r := by
    simp only [AtRank, columnBorder_iff_tensorBorder hn, columnOrdinary_iff_tensorOrdinary hn] at h
    exact h
  exact ⟨conv 3 4 (by decide) (p3_border_eq_4 φ).2.2,
    conv 4 8 (by decide) (p4_border_eq_8 φ).2.2⟩

/-- Minimum of an inhabited rank predicate. Attainment is proved using
an actual decomposition at a specified finite budget. -/
def leastRank (P : ℕ → Prop) := sInf {m | P m}

theorem attained {P : ℕ → Prop} {k : ℕ} (h : P k) : AtRank P (leastRank P) :=
  ⟨Nat.sInf_mem (s := {m | P m}) ⟨k,h⟩, fun _ hk => Nat.sInf_le (s := {m | P m}) hk⟩

/-- The entire hierarchy, with geometric ranks over L and exact ranks over K. -/
theorem rank_hierarchy (φ : K →+* L) (hn : 2 ≤ n) :
    leastRank (WaringBorder L n) ⌈/⌉ ((2 : ℕ)^(n-1)) ≤ leastRank (Border L n) ∧
    leastRank (Border L n) ≤ min (leastRank (Ordinary K n)) (leastRank (TensorBorder L n)) ∧
    min (leastRank (Ordinary K n)) (leastRank (TensorBorder L n)) ≤
      leastRank (TensorOrdinary K n) ∧
    leastRank (TensorOrdinary K n) ≤ 2^(n-1) := by
  let G := 2^(n-1)
  have hp : 0 < n := by omega
  have hc := column_upper K hn
  have ht : TensorOrdinary K n G := (columnOrdinary_iff_tensorOrdinary hp).mp hc
  have topT := attained (P := TensorOrdinary K n) ht
  have ho (k) (h : TensorOrdinary K n k) : Ordinary K n k :=
    column_embedding ((columnOrdinary_iff_tensorOrdinary hp).mpr h)
  have hb (k) (h : TensorOrdinary K n k) : TensorBorder L n k :=
    (columnBorder_iff_tensorBorder hp).mp
      (subset_closed _ (column_scalar_extension φ ((columnOrdinary_iff_tensorOrdinary hp).mpr h)))
  have hbo (k) (h : Ordinary K n k) : Border L n k :=
    ordinary_border (scalar_extension φ h)
  have topO := attained (P := Ordinary K n) (ho _ ht)
  have topB := attained (P := Border L n) (hbo _ (ho _ ht))
  have topBT := attained (P := TensorBorder L n) (hb _ ht)
  have hw := waring_chow_ineq hn topB.1
  have topW := attained (P := WaringBorder L n) hw
  refine ⟨?_, le_min (topB.2 _ (hbo _ topO.1))
    (topB.2 _ (tensor_border ((columnBorder_iff_tensorBorder hp).mpr topBT.1))),
    min_le_of_left_le (topO.2 _ (ho _ topT.1)), topT.2 _ ht⟩
  rw [ceilDiv_le_iff_le_mul (Nat.pow_pos (by decide : 0 < 2)), Nat.mul_comm]
  exact topW.2 _ hw

end PermP4Grassmann
