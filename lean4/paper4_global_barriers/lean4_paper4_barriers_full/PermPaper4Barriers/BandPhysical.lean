module
public import PermPaper4Barriers.BandBlend
public import PermPaper4Barriers.GradPhysical

open MvPolynomial Finset Matrix
noncomputable section
namespace PermPaper4Barriers.Band
@[expose] public section

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Slots (n : ℕ) := Fin n × Cell n
variable {K A B : Type} [Field K] {n a : ℕ}

def gridParam (K : Type) [Field K] (n : ℕ) : Param n (Slots n) → K :=
  fun p => if p.2.1 = p.2.2.2 then
    match p.1 with
    | none => if p.2.2.1.val = 0 then 1 else 0
    | some i => if p.2.2.1.val = i.val+1 then 1 else 0
  else 0

theorem grid_frame (s : Sign n) : frame n (gridParam K n) s = grid K n s := by
  funext ⟨j,i,c⟩
  by_cases h : j = c
  · subst c
    by_cases hi : i.val = 0
    · simp [frame,gridParam,grid,glynnSign_val_zero s i hi,hi]
    let r : Fin (n-1) := ⟨i.val-1,by omega⟩
    have hr : ∀ t : Fin (n-1), i.val = t.val + 1 ↔ t = r := by
      intro t
      rw [Fin.ext_iff]
      unfold r; dsimp; omega
    simp [frame,gridParam,grid,glynnSign_val_pos s i hi,hi,hr,ite_mul]
    simp [bit,r]
  · simp [frame,gridParam,grid,h]

variable [Fintype A] [CharZero K]

theorem grid_rank (N : Grad.Forms (Cell n) K n →ₗ[K] Matrix B A K) :
    (signed n (fun s => N (Grad.splitForm (grid K n s)))).rank = (N (Grad.target K n)).rank := by
  have h : (∑ s : Sign n, chi K univ s • Grad.splitForm (grid K n s)) =
      (2:K)^(n-1) • Grad.target K n := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [SetLike.val_smul,Grad.target]
    exact glynn K n
  have hh := congrArg N h
  rw [map_sum,map_smul] at hh
  simp only [map_smul] at hh
  rw [signed,hh,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
    (show (2:K)^(n-1) ≠ 0 from pow_ne_zero _ (by norm_num)))]

section Actual
variable {S T : Type} [Fintype S] [Fintype T] {E : S → Type} {F : T → Type}
    [∀ u, Fintype (E u)] [∀ v, Fintype (F v)]
    (k : S → ℕ) (l : T → ℕ)
    (e : ∀ u, Grad.Forms (Cell n) K (k u) ≃ₗ[K] (E u → K))
    (f : ∀ v, Grad.Forms (Cell n) K (l v) ≃ₗ[K] (F v → K))

/-- Compression on the actual product locus. The witness is one genuine split form. -/
theorem polarized_band (hn : 1 ≤ n) (ha : a ≤ n)
    (N : Grad.Forms (Cell n) K n →ₗ[K] Matrix (Σ v, F v) (Σ u, E u) K)
    (M : Matrix (Face n l) (Face n k) (MvPolynomial (Slots n) K))
    (hb : Banded n a (fun j => k j.1) (fun i => l i.1) M)
    (he : ∀ w, N (Grad.splitForm w) =
      atFrame ((endpoint n l f)ᵀ * M * endpoint n k e) w) :
    ∃ z, (N (Grad.target K n)).rank ≤ U n a * (N (Grad.splitForm z)).rank := by
  let q : Fin n ↪ Cell n := ⟨fun j => (j,j),fun _ _ h => congrArg Prod.fst h⟩
  have hy : ∃ y, (atFrame (endpoint n l f)ᵀ y).rank = Fintype.card (Face n l) := by
    obtain ⟨y,hy⟩ := endpoint_full l f q
    exact ⟨y,(rank_transpose (atFrame (endpoint n l f) y)).trans hy⟩
  have hlen {V : Type} (d : V → ℕ) (x : Face n d) : d x.1 ≤ n := by
    rw [← x.2.property]
    simpa using card_le_univ x.2.val
  obtain ⟨z,hz⟩ := bandwidth (endpoint n l f)ᵀ M (endpoint n k e) hn ha _ _
    (hlen k) (hlen l) (fun b i => endpoint_degree l f i b) (endpoint_degree k e)
    hb hy (endpoint_full k e q) (gridParam K n)
  simp_rw [grid_frame,← he,grid_rank] at hz
  exact ⟨z,hz⟩

end Actual
end
end PermPaper4Barriers.Band
