module
public import PermAllN.Wave93.FullMult

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

def localAction (P : Parent K n) : J K n 2 →ₗ[K] Module.End K (Sq K (Fin n)) :=
  LinearMap.mk₂ K (fun q x => sqMul (slotMap P q.val.val) x)
    (by intros; simp) (by intros; simp)
    (by intros; simp) (by intros; simp)

abbrev localX (P : Parent K n) (j : ℕ) := (X P j).map embedLayer

abbrev timesY (P : Parent K n) :=
  spread (P := ↥(J K n 2)) (localAction P)

abbrev powerY (P : Parent K n) :=
  iter (P := ↥(J K n 2)) (localAction P)

theorem local_product (P : Parent K n) (j : ℕ) :
    timesY P (localX P j) ≤ localX P (j+2) := by
  apply iSup_le
  intro q
  rintro _ ⟨_,⟨_,⟨D,rfl⟩,rfl⟩,rfl⟩
  refine ⟨_,⟨mulOp D q.val,rfl⟩,?_⟩
  change embedLayer (read P _ _) = sqMul _ (embedLayer (read P j D))
  rw [embed_read,embed_read,mulOp_val,slotMap_mul,sqMul_comm]

theorem local_inclusion (P : Parent K n) (j r : ℕ) :
    powerY P (localX P j) r ≤ localX P (j+2*r) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [show j+2*(r+1) = j+2*r+2 by omega]
    exact (iSup_mono fun _ => Submodule.map_mono ih).trans (local_product P _)

theorem parent_full_mult (P : Parent K n) (j r : ℕ) (hr : 2 ≤ r)
    (A : Submodule K (Sq K (Fin n))) (ha : A ≤ localX P (j+2*(r-1)))
    (hm : powerY P (localX P j) r = localX P (j+2*r)) :
    let t := finrank K (localX P (j+2*r)) - finrank K (timesY P A)
    let d := finrank K (localX P (j+2*(r-1))) - finrank K A
    t^(r-1) ≤ d^r ∧ (r = 2 → t ≤ (d+1).choose 2) := by
  have hc (a b) : Commute (localAction P a) (localAction P b) := by
    apply LinearMap.ext
    intro x
    change sqMul _ (sqMul _ x) = sqMul _ (sqMul _ x)
    rw [← sqMul_assoc,← sqMul_assoc,sqMul_comm (slotMap P a.val.val)]
  have ht : timesY P A ≤ localX P (j+2*r) := by
    rw [show j+2*r = j+2*(r-1)+2 by omega]
    exact (iSup_mono fun _ => Submodule.map_mono ha).trans (local_product P _)
  have b := full_mult (P := ↥(J K n 2)) (localAction P) hc (localX P j) A (localX P (j+2*(r-1))) (localX P (j+2*r)) r hr
  have c := b ha (local_inclusion P j (r-1)) hm ht
  exact c

end PermAllN.Wave93
