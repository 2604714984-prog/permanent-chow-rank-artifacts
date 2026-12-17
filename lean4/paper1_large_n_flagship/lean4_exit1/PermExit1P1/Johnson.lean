module

public import PermExit1P1.Incidence

@[expose] public section

open Finset Matrix Module
noncomputable section
namespace Perm86.P1


abbrev ArrayAt (N k : ℕ) := Slice N k → ℝ

def harmonic (N k : ℕ) : Submodule ℝ (ArrayAt N k) :=
  if k = 0 then ⊤ else LinearMap.ker (inc N (k-1) k)ᵀ.mulVecLin

def block (N s k : ℕ) := (harmonic N k).map (inc N k s).mulVecLin

def laplacian (N s : ℕ) : Matrix (Slice N s) (Slice N s) ℝ :=
  (((N:ℝ)-s)*(s+1)) • (1 : Matrix _ _ ℝ) - (inc N s (s+1))ᵀ * inc N s (s+1)

def eigen (N k : ℕ) : ℝ := k*((N:ℝ)-k+1)

variable {N k s : ℕ} {c : ArrayAt N k}

theorem downOnHarmonic (h : s+1 ≤ N) (hc : c ∈ harmonic N k) :
    (inc N s (s+1))ᵀ *ᵥ (inc N k (s+1) *ᵥ c) =
      ((N:ℝ)-s-k) • (inc N k s *ᵥ c) := by
  rw [mulVec_mulVec]
  cases k with
  | zero =>
    have e : (inc N s (s+1))ᵀ * inc N 0 (s+1) = ((N:ℝ)-s-0) • inc N 0 s := by
      ext S A
      have ha := card_eq_zero.mp A.property
      rw [commonUpper h, ha, union_empty, S.property, show N-(s+1) = N-s-1 by omega,
        Nat.choose_symm (show 1 ≤ N-s by omega),
        Nat.choose_one_right, Nat.cast_sub (by omega), Matrix.smul_apply]
      simp [inc, ha]
    rw [e, smul_mulVec]
    simp
  | succ k =>
    have hz : (inc N k (k+1))ᵀ *ᵥ c = 0 := by
      rw [mulVec_transpose]
      simpa [harmonic, LinearMap.mem_ker] using hc
    rw [lowerInc h, add_mulVec, smul_mulVec, ← mulVec_mulVec, hz, mulVec_zero, add_zero]
    push_cast
    rfl

theorem upInclusion (hk : k ≤ s) (c : ArrayAt N k) :
    inc N s (s+1) *ᵥ (inc N k s *ᵥ c) =
      ((s:ℝ)+1-k) • (inc N k (s+1) *ᵥ c) := by
  rw [mulVec_mulVec, incChain hk, show s+1-k = (s-k)+1 by omega,
    Nat.choose_succ_self_right, smul_mulVec, Nat.cast_add, Nat.cast_sub hk, Nat.cast_one]
  rw [show (s:ℝ)-k+1 = s+1-k by ring]

theorem doubleStep (hk : k ≤ s) (hs : k+s ≤ N) (hc : c ∈ harmonic N k) :
    let A := inc N s (s+1)
    (Aᵀ * A) *ᵥ (inc N k s *ᵥ c) =
      (((s:ℝ)+1-k)*((N:ℝ)-s-k)) • (inc N k s *ᵥ c) := by
  dsimp only
  by_cases h : s+1 ≤ N
  · rw [← mulVec_mulVec, upInclusion hk, mulVec_smul, downOnHarmonic h hc, smul_smul]
  · have e : inc N s (s+1) = 0 := by
      ext S
      have h' := card_le_univ S.val
      rw [S.property, Fintype.card_fin] at h'
      omega
    have hz : k = 0 := by omega
    have hn : N = s := by omega
    rw [e, show (N:ℝ)-s-k = 0 by rw [hn, hz]; simp]
    simp

theorem blockEigen (hk : k ≤ s) (hs : k+s ≤ N) {x : ArrayAt N s} (hx : x ∈ block N s k) :
    laplacian N s *ᵥ x = eigen N k • x := by
  obtain ⟨c,hc,rfl⟩ := hx
  change laplacian N s *ᵥ (inc N k s *ᵥ c) = eigen N k • (inc N k s *ᵥ c)
  rw [laplacian, sub_mulVec, smul_mulVec, one_mulVec, doubleStep hk hs hc, ← sub_smul]
  congr 1
  unfold eigen
  ring

theorem inclusionGram (hk : k ≤ s) (hs : k+s ≤ N) (hc : c ∈ harmonic N k) :
    (inc N k s *ᵥ c) ⬝ᵥ (inc N k s *ᵥ c) =
      ((N-2*k).choose (s-k) : ℝ) * (c ⬝ᵥ c) := by
  induction s, hk using Nat.le_induction with
  | base => simp [incSelf]
  | succ s hk ih =>
    have t := dotProduct_mulVec (inc N k (s+1) *ᵥ c) (inc N s (s+1)) (inc N k s *ᵥ c)
    rw [upInclusion hk, dotProduct_smul, ← mulVec_transpose, downOnHarmonic (by omega) hc,
      smul_dotProduct, ih (by omega), smul_eq_mul, smul_eq_mul] at t
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (N-2*k) (s-k))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (show s-k ≤ N-2*k by omega), Nat.cast_sub (show 2*k ≤ N by omega),
      Nat.cast_sub hk] at e
    push_cast at e
    apply mul_left_cancel₀ (show (s:ℝ)+1-k ≠ 0 by
      have : (k:ℝ) ≤ s := by exact_mod_cast hk
      linarith)
    rw [t, show s+1-k = (s-k)+1 by omega]
    linear_combination -(c ⬝ᵥ c) * e

theorem fallingRatio (hk : k ≤ s) (hs : k+s ≤ N) :
    ((N-2*k).choose (s-k) : ℝ) / N.choose s =
    (s.descFactorial k : ℝ) * (N-s).descFactorial k / N.descFactorial (2*k) := by
  have e : (N-2*k).choose (s-k) * N.descFactorial (2*k) =
      s.descFactorial k * (N-s).descFactorial k * N.choose s := by
    apply Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (Nat.factorial_pos (s-k)) (Nat.factorial_pos (N-s-k)))
    have eq := Nat.choose_mul_factorial_mul_factorial (show s-k ≤ N-2*k by omega)
    rw [show N-2*k-(s-k) = N-s-k by omega] at eq
    calc
      _ = (N-2*k).choose (s-k) * (s-k).factorial * (N-s-k).factorial *
          N.descFactorial (2*k) := by ring
      _ = N.factorial := by rw [eq, Nat.factorial_mul_descFactorial (by omega)]
      _ = N.choose s * ((s-k).factorial * s.descFactorial k) *
          ((N-s-k).factorial * (N-s).descFactorial k) := by
        rw [Nat.factorial_mul_descFactorial hk, Nat.factorial_mul_descFactorial (by omega),
          Nat.choose_mul_factorial_mul_factorial (by omega)]
      _ = _ := by ring
  have h₁ : (0:ℝ) < N.choose s := by exact_mod_cast Nat.choose_pos (by omega : s ≤ N)
  have h₂ : (0:ℝ) < N.descFactorial (2*k) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (by omega : 2*k ≤ N))
  rw [div_eq_div_iff h₁.ne' h₂.ne']
  exact_mod_cast e

end Perm86.P1
