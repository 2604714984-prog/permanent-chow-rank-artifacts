module
public import PermAllN.Wave93.TailSelect

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable [Fintype I] [DecidableEq I] {w : I → K} {L : I → Parent K n}
variable [CharZero K]

theorem extension_pay (hl : ∀ i u, L i u ≠ 0) {Q T : Finset I} (hq : Q ⊆ T)
    (j : ℕ) (hj : 2*j+2 ≤ n) : a L T j + b L Q (j+2) ≤ b L T (j+2) + a L Q j := by
  obtain ⟨p,hp,hg⟩ := common L hl
  let q : J K n 2 := ⟨p,hp⟩
  suffices ∀ S : Finset I, a L (S ∪ Q) j + b L Q (j+2) ≤ b L (S ∪ Q) (j+2) + a L Q j by
    simpa only [union_eq_left.mpr hq] using this T
  intro S
  induction S using Finset.induction_on with
  | empty => simp [add_comm]
  | @insert i S _ ih =>
    rw [insert_union]
    have ha : a L (insert i (S ∪ Q)) j = a L (S ∪ Q) j +
        finrank K (slice (W L j) (S ∪ Q) i) := add_coord _ _ _
    have hb : b L (insert i (S ∪ Q)) (j+2) = b L (S ∪ Q) (j+2) +
        finrank K (slice (M L (j+2)) (S ∪ Q) i) := add_coord _ _ _
    have := slice_increase L (S ∪ Q) i j q (hg i) hj
    omega

def subtotal (L : I → Parent K n) (T : Finset I) (j : ℕ) :=
  arm (fun u => a L T u - b L T u) j

omit [DecidableEq I] in
theorem projection_start (h : TrueTable w L) (Q : Finset I) (j : ℕ) (hj : j ≤ 1) :
    b L Q j = 0 := by
  have e := start_width h j hj
  have d : finrank K (M L j) + n.choose j ^ 2 = width L j := true_width h _
  rw [e] at d
  have hz : finrank K (M L j) = 0 := Nat.add_right_cancel (d.trans (zero_add _).symm)
  exact Nat.eq_zero_of_le_zero ((Submodule.finrank_map_le _ _).trans_eq hz)

theorem extension_arm (h : TrueTable w L) (hl : ∀ i u, L i u ≠ 0) {Q T : Finset I}
    (hq : Q ⊆ T) (t : ℕ) (ht : 2*t ≤ n+2) :
    subtotal L T t + a L Q t ≤ a L T t + subtotal L Q t := by
  unfold subtotal
  induction t using Nat.twoStepInduction with
  | zero => simp only [arm_zero,projection_start h _ _ (by decide : 0 ≤ 1),Nat.sub_zero,le_refl]
  | one => simp only [arm_one,projection_start h _ _ (by decide : 1 ≤ 1),Nat.sub_zero,le_refl]
  | more j ih _ =>
    rw [arm_add,arm_add]
    have := ih (by omega)
    have := extension_pay hl hq j (by omega)
    have := (prefix_order L T (j+2)).1
    have := (prefix_order L Q (j+2)).1
    omega

end PermAllN.Wave93
