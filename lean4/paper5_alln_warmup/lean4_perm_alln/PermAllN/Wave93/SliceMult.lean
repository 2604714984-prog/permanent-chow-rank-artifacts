module
public import PermAllN.Wave93.ParentMult
public import PermAllN.Wave93.ThresholdCuts

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

theorem slice_mult_bound (L : I → Parent K n) (S : Finset I) (i : I) (j : ℕ) :
    timesY (L i) ((slice (W L j) S i).map embedLayer) ≤
      (slice (M L (j+2)) S i).map embedLayer := by
  apply iSup_le
  intro q
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨_,lift_slice L S i j hx (show read (L i) 2 q.val ∈ Y (L i) from ⟨q,rfl⟩),?_⟩
  rw [embedLayer_layerMul,embed_read]
  exact sqMul_comm _ _

theorem slice_full_mult (L : I → Parent K n) (S : Finset I) (i : I)
    (j r : ℕ) (hr : 2 ≤ r)
    (hm : powerY (L i) (localX (L i) j) r = localX (L i) (j+2*r)) :
    let d := finrank K (X (L i) (j+2*(r-1))) - finrank K (slice (W L (j+2*(r-1))) S i)
    let t := finrank K (X (L i) (j+2*r)) - finrank K (slice (M L (j+2*r)) S i)
    t^(r-1) ≤ d^r ∧ (r = 2 → t ≤ (d+1).choose 2) := by
  let m := j+2*(r-1)
  intro d t
  have h₁ := slice_mult_bound L S i m
  rw [show m+2=j+2*r by unfold m; omega] at h₁
  have h₂ := parent_full_mult (L i) j r hr _ (Submodule.map_mono (slice_actual L S i m).2) hm
  have h₃ := Submodule.finrank_mono h₁
  have eq (k : ℕ) (A : Submodule K (Layer K (Fin n) k)) :
      finrank K (A.map embedLayer) = finrank K A := dim_map embedLayer_injective _
  simp only [localX,eq] at h₂ h₃
  have ht := Nat.sub_le_sub_left h₃ (finrank K (X (L i) (j+2*r)))
  exact ⟨(Nat.pow_le_pow_left ht _).trans h₂.1,fun e => ht.trans (h₂.2 e)⟩

theorem TrueTable_slice_full_mult [CharZero K] {m : ℕ} (T : Table K n m)
    (h : TrueTable T.w T.L) (S : Finset (active T)) (i : active T) (j r : ℕ) (hr : 2 ≤ r)
    (hm : powerY (T.L i) (localX (T.L i) j) r = localX (T.L i) (j+2*r)) :
    let L := parents T
    let d := finrank K (X (T.L i) (j+2*(r-1))) - finrank K (slice (W L (j+2*(r-1))) S i)
    let t := finrank K (X (T.L i) (j+2*r)) - finrank K (slice (M L (j+2*r)) S i)
    TrueTable (weights T) L ∧ t^(r-1) ≤ d^r ∧ (r = 2 → t ≤ (d+1).choose 2) := by
  exact ⟨(reduced T h).1,slice_full_mult (parents T) S i j r hr hm⟩

end PermAllN.Wave93
