module

public import PermExit1.MergeTransport

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge
open PermExit1 Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n j : ℕ} {ι : Type v} [Fintype ι]
    {L : ι → Parent K n} {n2 : 2 ≤ n}

open MvPolynomial F3
variable [CharZero K] (a : PermExit1P3C.EvalFamily K n ι L n2)

theorem polar_col (y : Hom K n j) (x : PermExit1P3C.evalSpace K n a.tagged j) :
    pullPolar (family a) j y (cols a j x) = PermExit1P3C.ContactEdge.polarRead a j y x := by
  change constantCoeff (act ((family a).π j _).val y.val) =
    (PermExit1P3C.act K n (a.π j x).val.val y.val).coeff 0
  rw [pi_col,act_eq]
  rfl

theorem polar_mem (D : Finset ι) (hj : j ≤ n) (y : Hom K n j) :
    y ∈ liftedContact (family a) D j hj ↔
      PermExit1P3C.ContactEdge.polarRead a j y ∈ range (PermExit1P3C.evalMap a D j hj).dualMap ∧
      ∃ q : PermExit1P3C.Op K n (n-j), PermExit1P3C.act K n q.val.val (PermExit1P3C.target K n).val = y.val := by
  rw [liftedContact,Submodule.mem_inf,Submodule.mem_comap,
    range_dualMap_eq_dualAnnihilator_ker,range_dualMap_eq_dualAnnihilator_ker,
    Submodule.mem_dualAnnihilator,Submodule.mem_dualAnnihilator]
  apply and_congr
  · constructor
    · intro H x hx
      rw [← polar_col]
      exact H _ ((ker_col a D hj x).mpr hx)
    · intro H z hz
      obtain ⟨x,rfl⟩ := (cols a j).surjective z
      rw [polar_col]
      exact H _ ((ker_col a D hj x).mp hz)
  · constructor
    · rintro ⟨q,rfl⟩
      obtain ⟨x,rfl⟩ := (op K n (n-j)).surjective q
      exact ⟨x,act_eq _ _⟩
    · rintro ⟨q,hq⟩
      exact ⟨op K n _ q,Subtype.ext ((act_eq _ _).symm.trans hq)⟩

theorem delete (D : Finset ι) (hj : j+1 ≤ n)
    (lo : a.valid j) (hi : a.valid (j+1)) (hc : PermExit1P3C.ContactEdge a j) :
    (j+1)^2 * PermExit1P3C.cRank a D (j+1) hj ≤
      (n-(j+1)+1)^2 * PermExit1P3C.cRank a D j (by omega) := by
  rw [← c_eq,← c_eq]
  apply contactDelete (family a) D ⟨by omega,hj⟩ ⟨lo,hi⟩
  · intro g y
    obtain ⟨hB,hP⟩ := (polar_mem a D hj y.val).mp y.2
    obtain ⟨x,hx,hxB,hxP⟩ := hc.polar_close D hj g _ hB hP
    exact ⟨⟨x,(polar_mem a D (by omega) x).mpr ⟨hxB,hxP⟩⟩,hx⟩
  · intro x y e
    apply Subtype.ext
    apply hc.polar_injective
    apply LinearMap.ext
    intro z
    rw [← polar_col,← polar_col]
    exact LinearMap.congr_fun e (cols a j z)

open F4_0

theorem fullShadow (E : Finset ι) (i : ι) (hi : F4_0.FullAt (L i) n2)
    (hj : j+2 ≤ n) (ok : a.valid j) (ok' : a.valid (j+2)) :
    n.choose (j+2) * PermExit1P3C.vInc a E i j (by omega) ≤ n.choose j * PermExit1P3C.bInc a E i (j+2) hj := by
  let A := family a
  let V := lift (L i) j (by omega) .inSide (Vij A E i j (by omega))
  let W := lift (L i) (j+2) hj .inSide (Nij A E i (j+2) hj)
  have hv : (pivots V).card = PermExit1P3C.vInc a E i j (by omega) := by
    rw [pivot_count,preimageLift,root,no_rad hi.1,finrank_bot,add_zero]
    exact (inc_eq a E i _ _).1
  have hw : (pivots W).card = PermExit1P3C.bInc a E i (j+2) hj := by
    rw [pivot_count,preimageLift,root,no_rad hi.1,finrank_bot,add_zero]
    exact (inc_eq a E i _ _).2
  have hs : (shadow (pivots V)).card ≤ PermExit1P3C.bInc a E i (j+2) hj := by
    rw [← hw]
    apply card_le_card
    apply pivot_shadow
    intro x hx y
    exact multiplyLift_readings A E i j (by omega) hj ok ok' .inSide x hx y (by rw [hi.2];trivial)
  have h := (doubleShadow hj (pivots V)).1
  rw [hv] at h
  have hk : n.choose (j+2) * (j+2).choose 2 = n.choose j * (n-j).choose 2 := by
    have he := Nat.choose_mul (n := n) (show j ≤ j+2 by omega)
    rw [← Nat.choose_symm (show j ≤ j+2 by omega)] at he
    simpa using he
  have hl := h.trans (Nat.mul_le_mul_right _ hs)
  apply le_of_mul_le_mul_right _ (Nat.choose_pos (show 2 ≤ j+2 by omega))
  rw [mul_right_comm,hk,mul_assoc,mul_comm _ (PermExit1P3C.vInc ..),mul_assoc]
  exact Nat.mul_le_mul_left _ hl

end Perm86.Merge
