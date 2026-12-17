module
public import PermPaper4Barriers.BandGeneric

open Finset Matrix MvPolynomial
noncomputable section
namespace PermPaper4Barriers.Band
@[expose] public section
variable {K A B I J D : Type} [Field K] {n a : ℕ}
  [Fintype A] [Fintype B] [Fintype J] [Fintype D]

/-- The compressed symbol may have arbitrary polynomial entries of the
indicated degrees, even inhomogeneous and without permutation symmetry. -/
def Banded (n a : ℕ) (k : D → ℕ) (l : J → ℕ) (M : Matrix J D (MvPolynomial I K)) : Prop :=
  ∀ i j, M i j ≠ 0 → n ≤ k j + l i + a ∧ k j + l i ≤ n ∧ (M i j).totalDegree ≤ n-k j-l i

variable (Y : Matrix B J (MvPolynomial I K)) (M : Matrix J D (MvPolynomial I K))
  (W : Matrix D A (MvPolynomial I K))

omit [Fintype A] [Fintype B] [Fintype D] in
theorem col_degree {k : D → ℕ} {l : J → ℕ}
    (hy : ∀ b i, (Y b i).totalDegree ≤ l i) (hb : Banded n a k l M)
    (b : B) (j : D) : ((Y * M) b j).totalDegree ≤ n-k j := by
  rw [Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro i _
  by_cases h : M i j = 0
  · simp [h]
  obtain ⟨_,_,hd⟩ := hb i j h
  exact (totalDegree_mul ..).trans ((Nat.add_le_add (hy b i) hd).trans (by omega))

omit [Fintype A] [Fintype B] [Fintype J] in
theorem row_degree {k : D → ℕ} {l : J → ℕ}
    (hw : ∀ j b, (W j b).totalDegree ≤ k j) (hb : Banded n a k l M)
    (i : J) (b : A) : ((M * W) i b).totalDegree ≤ n-l i := by
  rw [Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro j _
  by_cases h : M i j = 0
  · simp [h]
  obtain ⟨_,_,hd⟩ := hb i j h
  exact (totalDegree_mul ..).trans ((Nat.add_le_add hd (hw j b)).trans (by omega))

variable [CharZero K]

/-- Generic maximal compression really is attainable on a product. -/
theorem compression
    (hy : ∃ y, (atFrame Y y).rank = Fintype.card J)
    (hw : ∃ w, (atFrame W w).rank = Fintype.card D)
    (v : I → K) :
    ∃ z, (atFrame M v).rank ≤ (atFrame (Y*M*W) z).rank := by
  obtain ⟨y,ey⟩ := hy
  obtain ⟨w,ew⟩ := hw
  obtain ⟨p,hp,ep⟩ := rank_open Y y
  obtain ⟨q,hq,eq⟩ := rank_open W w
  obtain ⟨z,hz,hz'⟩ := meet (rank_open M v)
    (P := _) (Q := fun x => eval x p ≠ 0 ∧ eval x q ≠ 0)
    ⟨p*q,mul_ne_zero hp hq,fun x => by rw [map_mul,mul_ne_zero_iff]; exact id⟩
  refine ⟨z,?_⟩
  rw [at_mul,at_mul]
  have h₁ := ep _ hz'.1
  have h₂ := eq _ hz'.2
  have h₃ := rank_mul_ge (atFrame Y z) (atFrame M z)
  have h₄ := rank_mul_ge (atFrame Y z * atFrame M z) (atFrame W z)
  omega

theorem bandwidth (hn : 1 ≤ n) (ha : a ≤ n) (k : D → ℕ) (l : J → ℕ)
    (hk : ∀ j, k j ≤ n) (hl : ∀ i, l i ≤ n)
    (hy : ∀ b i, (Y b i).totalDegree ≤ l i) (hw : ∀ j b, (W j b).totalDegree ≤ k j)
    (hb : Banded n a k l M)
    (hy' : ∃ y, (atFrame Y y).rank = Fintype.card J)
    (hw' : ∃ w, (atFrame W w).rank = Fintype.card D) (p : Param n I → K) :
    ∃ z, (signed n (fun s => atFrame (Y*M*W) (frame n p s))).rank ≤
      U n a * (atFrame (Y*M*W) z).rank := by
  obtain ⟨v,hv⟩ := maximum M
  obtain ⟨z,hz⟩ := compression Y M W hy' hw' v
  let R := (atFrame M v).rank
  obtain ⟨r,c,_,hd⟩ := minor (atFrame M v)
  let q := (M.submatrix r c).det
  have ed (w : I → K) : eval w q = ((atFrame M w).submatrix r c).det := RingHom.map_det _ _
  have hq : q ≠ 0 := fun h => hd (by rw [← ed,h,map_zero])
  obtain ⟨y,hp,hm⟩ := common_frame (Y*M*W) p q hq
  let u := frame n y
  let C₀ := fun s => (atFrame M (u s)).submatrix r c
  let Y₀ := fun s => (atFrame (Y*M) (u s)).submatrix id c
  let W₀ := fun s => (atFrame (M*W) (u s)).submatrix r id
  have hdet (s : Sign n) : (C₀ s).det ≠ 0 := (ed (u s)) ▸ hm s
  have hfac : (fun s => atFrame (Y*M*W) (frame n y s)) =
      fun s => Y₀ s * (C₀ s)⁻¹ * W₀ s := by
    funext s
    have hsk := skeleton (atFrame M (u s)) r c (hdet s)
      ((hv _).trans (Fintype.card_fin R).symm.le)
    dsimp only [Y₀,C₀,W₀,u]
    rw [at_mul,at_mul,at_mul]
    rw [Matrix.submatrix_mul _ _ id id c Function.bijective_id,
        Matrix.submatrix_mul _ _ r id id Function.bijective_id]
    unfold u at hsk
    conv_lhs => rw [hsk]
    simp only [Matrix.submatrix_id_id,Matrix.mul_assoc]
  refine ⟨z,hp.trans ?_⟩
  rw [hfac]
  have hbound : Fintype.card (Fin R) ≤ (atFrame (Y*M*W) z).rank := by
    rw [Fintype.card_fin]
    exact hz
  refine le_trans ?_ (Nat.mul_le_mul_left (U n a) hbound)
  refine band_cut hn ha Y₀ C₀ W₀ (k ∘ c) (l ∘ r) hdet ?_ ?_ ?_
  · exact fun b j => ⟨hk _, frame_low y _ (col_degree Y M hy hb b (c j))⟩
  · exact fun i b => ⟨hl _, frame_low y _ (row_degree M W hw hb (r i) b)⟩
  · intro i j
    by_cases h : M (r i) (c j) = 0
    · left
      intro s
      change eval _ (M (r i) (c j)) = 0
      rw [h,map_zero]
    obtain ⟨h₁,h₂,h₃⟩ := hb _ _ h
    exact Or.inr ⟨h₁,h₂,frame_low y _ h₃⟩

end
end PermPaper4Barriers.Band
