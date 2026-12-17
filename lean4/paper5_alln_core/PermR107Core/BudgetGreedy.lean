module
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace PermR107Core
open Finset
open scoped Classical

variable {n k : ℕ}

/-- All results apply to the linear matroid of the actual slots and also to
arbitrary finite matroids, without a representability hypothesis. -/
def slotRank (M : Matroid (Fin n)) (A : Finset (Fin n)) := (M.eRk A).toNat

theorem slotRank_of_basis {M : Matroid (Fin n)} {A : Finset (Fin n)} {B : Set (Fin n)}
    (h : M.IsBasis' B A) : B.toFinset.card = slotRank M A := by
  classical
  unfold slotRank
  rw [← h.encard_eq_eRk]
  have hB := Set.encard_coe_eq_coe_finsetCard B.toFinset
  rw [Set.coe_toFinset] at hB
  rw [hB]
  simp

theorem indep_card_le_slotRank {M : Matroid (Fin n)} {A I : Finset (Fin n)}
    (h : M.Indep I) (hi : I ⊆ A) : I.card ≤ slotRank M A := by
  classical
  obtain ⟨B,hB,hI⟩ := h.subset_isBasis'_of_subset (Finset.coe_subset.mpr hi)
  rw [← slotRank_of_basis hB]
  exact card_le_card (by simpa using Finset.coe_subset.mp (show (I : Set (Fin n)) ⊆
    (B.toFinset : Set (Fin n)) by simpa using hI))

/-- Greedy extension along an arbitrary nested chain, truncated at k.
The final set simultaneously realizes all prefix ranks. -/
theorem greedy_chain (M : Matroid (Fin n)) (k : ℕ)
    (A : ℕ → Finset (Fin n)) (hA : Monotone A) (m : ℕ) :
    ∃ T : Finset (Fin n), M.Indep T ∧ T ⊆ A m ∧ T.card ≤ k ∧
      ∀ a ≤ m, (A a ∩ T).card = min k (slotRank M (A a)) := by
  classical
  induction m with
  | zero =>
    obtain ⟨B,hB⟩ := M.exists_isBasis' (A 0)
    obtain ⟨T,_,hT,ht⟩ := exists_subsuperset_card_eq (empty_subset B.toFinset)
      (n := min k (slotRank M (A 0))) (by simp) (by rw [slotRank_of_basis hB]; exact min_le_right _ _)
    have hs : (T : Set (Fin n)) ⊆ B := by simpa using Finset.coe_subset.mpr hT
    have hsub := Finset.coe_subset.mp (hs.trans hB.subset)
    refine ⟨T,hB.indep.subset hs,hsub,by omega,?_⟩
    intro a ha
    rw [show a=0 by omega,inter_eq_right.mpr hsub,ht]
  | succ m ih =>
    obtain ⟨I,hI,hIA,hk,hprev⟩ := ih
    have hsub := hIA.trans (hA (Nat.le_succ m))
    obtain ⟨B,hB,hIB⟩ := hI.subset_isBasis'_of_subset (Finset.coe_subset.mpr hsub)
    have hI' : I ⊆ B.toFinset := Finset.coe_subset.mp (by simpa using hIB)
    obtain ⟨T,hIT,hT,ht⟩ := exists_subsuperset_card_eq hI'
      (n := min k (slotRank M (A (m+1))))
      (le_min hk (indep_card_le_slotRank hI hsub)) (by rw [slotRank_of_basis hB]; exact min_le_right _ _)
    have hs : (T : Set (Fin n)) ⊆ B := by simpa using Finset.coe_subset.mpr hT
    have hTA := Finset.coe_subset.mp (hs.trans hB.subset)
    have hTI := hB.indep.subset hs
    refine ⟨T,hTI,hTA,by omega,?_⟩
    intro a ha
    rcases lt_or_eq_of_le ha with h|h
    · refine le_antisymm (le_min ((card_le_card inter_subset_right).trans (by omega : T.card ≤ k))
        (indep_card_le_slotRank (hTI.subset (Finset.coe_subset.mpr inter_subset_right))
          inter_subset_left)) ?_
      rw [← hprev a (by omega)]
      exact card_le_card (inter_subset_inter (Subset.refl _) hIT)
    · rw [h, inter_eq_right.mpr hTA, ht]

def vertex (T : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ T then 1 else 0

def vertices (M : Matroid (Fin n)) (k : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ T : Finset (Fin n), M.Indep T ∧ T.card = k ∧ x = vertex T}

def marginals (M : Matroid (Fin n)) (k : ℕ) := convexHull ℝ (vertices M k)

def sqNorm (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2

theorem vertex_sum (T A : Finset (Fin n)) :
    (∑ i ∈ A, vertex T i) = (A ∩ T).card := by
  unfold vertex
  rw [sum_ite_mem]
  simp

theorem marginal_sum_rank {M : Matroid (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ marginals M k) (A : Finset (Fin n)) :
    (∑ i, x i) = k ∧ (∑ i ∈ A, x i) ≤ (min k (slotRank M A) : ℕ) := by
  let S := {y : Fin n → ℝ | (∑ i, y i) = k ∧ (∑ i ∈ A, y i) ≤ (min k (slotRank M A) : ℕ)}
  suffices marginals M k ⊆ S from this hx
  refine convexHull_min ?_ ?_
  · rintro _ ⟨T,hT,hk,rfl⟩
    change (∑ i ∈ univ, vertex T i) = k ∧ _
    rw [vertex_sum, vertex_sum, univ_inter, hk]
    refine ⟨rfl, Nat.cast_le.mpr (le_min (hk ▸ card_le_card inter_subset_right) ?_)⟩
    exact indep_card_le_slotRank (hT.subset (Finset.coe_subset.mpr inter_subset_right))
      inter_subset_left
  · intro y hy z hz a b ha hb hab
    obtain ⟨hy₁,hy₂⟩ := hy
    obtain ⟨hz₁,hz₂⟩ := hz
    constructor
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
        hy₁, hz₁, ← add_mul, hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left hy₂ ha)
        (mul_le_mul_of_nonneg_left hz₂ hb)).trans_eq (by rw [← add_mul, hab, one_mul])

theorem marginal_min_exists {M : Matroid (Fin n)} (hk : k ≤ slotRank M univ) :
    ∃ x ∈ marginals M k, IsMinOn sqNorm (marginals M k) x := by
  classical
  have hs : (vertices M k).Finite := (Set.finite_range (vertex (n := n))).subset (by
    rintro _ ⟨T,_,_,rfl⟩
    exact ⟨T,rfl⟩)
  obtain ⟨T,hT,_,_,he⟩ := greedy_chain M k (fun _ => univ) monotone_const 0
  have ht := he 0 le_rfl
  rw [univ_inter, min_eq_left hk] at ht
  have hv : vertex T ∈ vertices M k := ⟨T,hT,ht,rfl⟩
  apply (hs.isCompact_convexHull ℝ).exists_isMinOn
    ⟨vertex T,subset_convexHull ℝ (vertices M k) hv⟩
  unfold sqNorm
  fun_prop

theorem marginal_variation {M : Matroid (Fin n)} {x y : Fin n → ℝ}
    (hx : x ∈ marginals M k) (hm : IsMinOn sqNorm (marginals M k) x)
    (hy : y ∈ marginals M k) : (∑ i, x i * (y i - x i)) ≥ 0 := by
  let D := ∑ i, x i * (y i - x i)
  let R := ∑ i, (y i - x i)^2
  by_contra! hd
  have hd' : D < 0 := hd
  have hr : 0 ≤ R := sum_nonneg fun i _ => sq_nonneg _
  let t := min 1 (-D / (R+1))
  have ht : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have ht' : t ≤ 1 := min_le_left _ _
  have htR : t * (R+1) ≤ -D :=
    (le_div_iff₀ (by linarith : 0 < R+1)).mp (min_le_right _ _)
  have hneg : t * (2*D+t*R) < 0 := mul_neg_of_pos_of_neg ht (by linarith)
  have hz := (convex_convexHull ℝ (vertices M k)) hx hy (sub_nonneg.mpr ht') ht.le
    (show 1-t+t=1 by ring)
  have hh := hm hz
  have he : sqNorm ((1-t) • x + t • y) - sqNorm x = t * (2*D+t*R) := by
    unfold sqNorm D R
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact (not_lt.mpr (sub_nonneg.mpr hh)) (he.trans_lt hneg)

end PermR107Core
