import PCore
import PermExit1.F4Project
import PermExit1.F4Complete

/-!
Integrability of component projections, including the first-derivative
cover of the unique active component. Use the original homogeneous
polynomials, polar maps and first-derivative cover `PermExit1.T0`.
-/

set_option maxHeartbeats 1600000
noncomputable section
namespace Paper1
open PermExit1 PermExit1.F4_0 PermExit1.F4_T.T
open Finset LinearMap MvPolynomial
universe u v w

variable {K : Type u} [Field K] {n j : ℕ} {ι : Type v} {γ : Type w}
    {D : Finset ι} {L : ι → Parent K n}

/-- If all derivatives of one admissible order vanish on a homogeneous
polynomial, Euler's identity gives vanishing at every lower order. -/
private theorem detect_order [CharZero K] {d r : ℕ} (p : Hom K n d)
    (hr : r ≤ d) (h : ∀ q : Op K n r, act q.val p.val = 0) : p = 0 := by
  induction r with
  | zero =>
    apply Subtype.ext
    have he : act 1 p.val = 0 := h ⟨1, isHomogeneous_one _ _⟩
    rwa [act_one] at he
  | succ r ih =>
    apply ih (by omega)
    intro q
    have vanish (g : Cell n) : pderiv g (act q.val p.val) = 0 := by
      rw [← act_X, ← act_mul, mul_comm]
      exact h (mulOp q (cellOp K g))
    have he := euler (diff (show r ≤ d by omega) q p)
    simp only [diff_val, vanish, mul_zero, sum_const_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- Differentiate a first derivative down to degree j. -/
private def lower (hj : j < n) (q : Op K n (n - 1 - j)) :
    Hom K n (n - 1) →ₗ[K] Hom K n j :=
  ((act q.val).domRestrict (homogeneousSubmodule (Cell n) K (n - 1))).codRestrict
    (homogeneousSubmodule (Cell n) K j) (fun p => by
      have he := act_homogeneous (Nat.sub_le (n - 1) j) q p
      rw [Nat.sub_sub_self (show j ≤ n - 1 by omega)] at he
      exact he)

private theorem lower_mem (hj : j < n) (q : Op K n (n - 1 - j)) (F : Hom K n n)
    {p : Hom K n (n - 1)} (hp : p ∈ range ((diff (show 1 ≤ n by omega)).flip F)) :
    lower hj q p ∈ range (polarMap F j hj.le) := by
  obtain ⟨b, rfl⟩ := hp
  let a : Op K n (n - j) := ⟨q.val * b.val, by
    have h := (mulOp q b).property
    rw [mulOp_val, show n - 1 - j + 1 = n - j by omega] at h
    exact h⟩
  exact ⟨a, Subtype.ext (act_mul q.val b.val F.val)⟩

private theorem lower_group (L : ι → Parent K n) (D : Finset ι)
    (hj : j < n) (q : Op K n (n - 1 - j)) :
    (∑ i : D, range ((diff (show 1 ≤ n by omega)).flip (term (L i.val)))) ≤
      (Z L D j hj.le).comap (lower hj q) := by
  rw [sum_spaces]
  refine iSup₂_le (fun i _ p hp => ?_)
  exact (show range (polarMap (term (L i.val)) j hj.le) ≤ Z L D j hj.le from
    le_iSup₂_of_le i.val i.property le_rfl) (lower_mem hj q _ hp)

/-- The fixed component accounts for the entire first-derivative target.
Split a first derivative once, before applying any lower-order test. -/
theorem active_covers [CharZero K] {G : Partition D γ} {hj : j ≤ n}
    (hjn : j < n) (direct : InternalDirectSum L hj G) (a : γ)
    (active : ∀ x ∈ Pspace K n j hj, projection direct a x = x)
    (cov : T0 (fun i : D => L i.val) (by omega)) :
    T0 (fun i : G.part a => L i.val) (by omega) := by
  classical
  have hn : 1 ≤ n := by omega
  let V := ∑ i : G.part a, range ((diff hn).flip (term (L i.val)))
  let W := ⨅ q : Op K n (n - 1 - j), ker ((projection direct a).comp (lower hjn q))
  have split : range ((diff hn).flip (target K n)) ≤ V ⊔ W := by
    unfold T0 at cov
    rw [sum_spaces] at cov
    apply cov.trans
    refine iSup₂_le (fun i _ => ?_)
    obtain ⟨b, hb, _⟩ := G.cover i.val i.property
    by_cases e : b = a
    · subst b
      apply le_sup_of_le_left
      unfold V
      rw [sum_spaces]
      exact le_iSup₂_of_le ⟨i.val, hb⟩ (mem_univ _) le_rfl
    · apply le_sup_of_le_right
      intro p hp
      simp only [W, Submodule.mem_iInf]
      intro q
      apply LinearMap.mem_ker.mpr
      have hz : lower hjn q p ∈ Z L (G.part b) j hj :=
        (show range (polarMap (term (L i.val)) j hj) ≤ Z L (G.part b) j hj from
          le_iSup₂_of_le i.val hb le_rfl) (lower_mem hjn q _ hp)
      exact ((exists_project direct a).choose_spec.2 b _ hz).trans (ite_eq_right e)
  intro x hx
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp (split hx)
  simp only [W, Submodule.mem_iInf] at hz
  have hz0 : z = 0 := by
    apply detect_order z (Nat.sub_le (n - 1) j)
    intro q
    have hid := active _ (lower_mem hjn q (target K n) hx)
    have hy' : lower hjn q y ∈ Z L (G.part a) j hj :=
      lower_group L (G.part a) hjn q hy
    have hfix : projection direct a (lower hjn q y) = lower hjn q y :=
      ((exists_project direct a).choose_spec.2 a _ hy').trans (ite_eq_left rfl)
    have hkill : projection direct a (lower hjn q z) = 0 :=
      LinearMap.mem_ker.mp (hz q)
    rw [← he, map_add, map_add, hfix, hkill, add_zero] at hid
    have hzero : lower hjn q z = 0 := add_left_cancel (hid.symm.trans (add_zero _).symm)
    exact congrArg Subtype.val hzero
  rw [hz0, add_zero] at he
  exact he ▸ hy

/-- Integrability, with the cover implication for the same unique component. -/
theorem integrable_cover [CharZero K] [Fintype γ] {G : Partition D γ} {hj : j ≤ n}
    (guard : 1 ≤ j ∧ j + 2 ≤ n) (direct : InternalDirectSum L hj G)
    (inc : Pspace K n j hj ≤ Z L D j hj ∧
      Pspace K n (j + 1) (by omega) ≤ Z L D (j + 1) (by omega)) :
    ∃! a, (∀ x ∈ Pspace K n j hj, projection direct a x = x) ∧
      (∀ b, b ≠ a → ∀ x ∈ Pspace K n j hj, projection direct b x = 0) ∧
      (T0 (fun i : D => L i.val) (by omega) →
       T0 (fun i : G.part a => L i.val) (by omega)) := by
  obtain ⟨a, ⟨ha, hb⟩, hu⟩ := integrable guard direct inc
  exact ⟨a, ⟨ha, hb, active_covers (by omega) direct a ha⟩,
    fun b h => hu b ⟨h.1, h.2.1⟩⟩

end Paper1
