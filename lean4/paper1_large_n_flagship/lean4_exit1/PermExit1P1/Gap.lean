module

public import PermExit1P1.Spectrum

@[expose] public section

open Finset Matrix Module
noncomputable section
namespace Perm86.P1


variable {N s k : ℕ}

theorem degreeZero (_hs : s ≤ N) : (fun _ => (1:ℝ)) ∈ block N s 0 := by
  refine ⟨fun _ => 1,by simp [harmonic],?_⟩
  ext S
  have he (A : Slice N 0) : A.val ⊆ S.val :=
    by rw [card_eq_zero.mp A.property]; exact empty_subset _
  simp only [mulVecLin_apply,mulVec,dotProduct,inc,of_apply,he,↓reduceIte,
    mul_one,sum_const,card_univ,sliceCard]
  simp

theorem constantBlock {x : ArrayAt N s} (hx : x ∈ block N s 0) :
    ∃ a, x = fun _ => a := by
  obtain ⟨c,_,rfl⟩ := hx
  refine ⟨∑ A, c A,?_⟩
  funext S
  have he (A : Slice N 0) : A.val ⊆ S.val := by
    rw [card_eq_zero.mp A.property]; exact empty_subset _
  simp only [mulVecLin_apply,mulVec,dotProduct,inc,of_apply,he,↓reduceIte,one_mul]

theorem crossZero {x y : ArrayAt N s} (hk : k+1 ≤ s) (hs : k+1+s ≤ N)
    (hx : x ∈ through N s k) (hy : y ∈ block N s (k+1)) :
    x ⬝ᵥ y = 0 := by
  let Z : Submodule ℝ (ArrayAt N s) :=
    { carrier := {z | z ⬝ᵥ y = 0}
      add_mem' := fun {a b} ha hb => by
        change a ⬝ᵥ y = 0 at ha
        change b ⬝ᵥ y = 0 at hb
        simp [add_dotProduct,ha,hb]
      zero_mem' := zero_dotProduct _
      smul_mem' := fun t a ha => by
        change a ⬝ᵥ y = 0 at ha
        simp [smul_dotProduct,ha] }
  have sub : through N s k ≤ Z := iSup_le fun i => iSup_le fun h =>
    fun _ hz => orthogonalBlocks (Nat.lt_succ_of_le h) hk hs hz hy
  exact sub hx

theorem blockSplit {x y : ArrayAt N s} (hk : k+1 ≤ s) (hs : k+1+s ≤ N)
    (hx : x ∈ through N s k) (hy : y ∈ block N s (k+1)) :
    let L := laplacian N s
    (x+y) ⬝ᵥ (x+y) = x ⬝ᵥ x + y ⬝ᵥ y ∧
    (x+y) ⬝ᵥ L *ᵥ (x+y) = x ⬝ᵥ L *ᵥ x + eigen N (k+1) * (y ⬝ᵥ y) ∧
    (∑ a, (x+y) a) = ∑ a, x a := by
  have h := crossZero hk hs hx hy
  have h0 := orthogonalBlocks (Nat.succ_pos k) hk hs (degreeZero (by omega)) hy
  have e : ∑ a, y a = 0 := by simpa [dotProduct] using h0
  have sym : (laplacian N s)ᵀ = laplacian N s := by simp [laplacian,transpose_mul]
  have h1 : y ⬝ᵥ laplacian N s *ᵥ x = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,sym,blockEigen hk hs hy,
      smul_dotProduct,dotProduct_comm y x,h,smul_zero]
  simp only [mulVec_add,dotProduct_add,add_dotProduct,blockEigen hk hs hy,dotProduct_smul,
    h,h1,dotProduct_comm y x,smul_eq_mul,Pi.add_apply,sum_add_distrib,e,add_zero,zero_add]
  exact ⟨trivial,trivial,trivial⟩

theorem gapThrough (hk : k ≤ s) (hs : k+s ≤ N) (x : ArrayAt N s)
    (hx : x ∈ through N s k) :
    (N:ℝ)*(x ⬝ᵥ x) ≤ x ⬝ᵥ laplacian N s *ᵥ x + N*(∑ a, x a)^2/N.choose s := by
  induction k generalizing x with
  | zero =>
    have h : x ∈ block N s 0 := by simpa [through] using hx
    rw [blockEigen hk hs h]
    obtain ⟨a,rfl⟩ := constantBlock h
    have hp : (0:ℝ) < N.choose s := by exact_mod_cast Nat.choose_pos (by omega : s ≤ N)
    simp [eigen,dotProduct]
    field_simp
    exact le_of_eq (by ring)
  | succ k ih =>
    rw [throughSucc] at hx
    obtain ⟨x,hx',y,hy,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨e1,e2,e3⟩ := blockSplit hk hs hx' hy
    rw [e1,e2,e3]
    have he : (N:ℝ) ≤ eigen N (k+1) := by
      have hl : (k:ℝ)+1 ≤ N := by exact_mod_cast (show k+1 ≤ N by omega)
      unfold eigen
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hn : 0 ≤ y ⬝ᵥ y := sum_nonneg fun _ _ => mul_self_nonneg _
    linarith [ih (by omega) (by omega) x hx',mul_le_mul_of_nonneg_right he hn]

theorem poincare (hs : s ≤ N) (x : ArrayAt N s) :
    (N:ℝ)*(x ⬝ᵥ x) ≤ x ⬝ᵥ laplacian N s *ᵥ x + N*(∑ a, x a)^2/N.choose s := by
  apply gapThrough (min_le_left s (N-s)) (by omega)
  rw [(johnsonSpectrum (k := 0) (Nat.zero_le s) (by omega : 0+s ≤ N)
    0 (Submodule.zero_mem _)).1]
  exact Submodule.mem_top

end Perm86.P1
