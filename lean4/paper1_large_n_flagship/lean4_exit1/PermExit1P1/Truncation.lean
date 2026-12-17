module

public import PermExit1P1.Influence

@[expose] public section

open Finset Matrix Module
noncomputable section
namespace Perm86.P1


variable {N s k K : ℕ} {ε : ℝ}

theorem truncate (f : ArrayAt N s) (hs : s < N) (_he : 0 < ε)
    (hlow : ∀ r ≤ K, ∀ y ∈ block N s r, f ⬝ᵥ y = y ⬝ᵥ y →
      dirichlet y ≤ ε*dirichlet f)
    (hk : k ≤ s) (ht : k+s ≤ N) (x : ArrayAt N s) (hx : x ∈ through N s k)
    (hp : ∀ z ∈ through N s k, f ⬝ᵥ z = x ⬝ᵥ z) :
    (N:ℝ)*(x ⬝ᵥ x) ≤ N*(∑ S, x S)^2 / N.choose s +
      (min k K:ℕ)*ε*dirichlet f + 2/((K:ℝ)+1)*dirichlet x := by
  induction k generalizing x with
  | zero =>
    have hb : x ∈ block N s 0 := by simpa [through] using hx
    have h0 : dirichlet x = 0 := by
      rw [dirichlet,blockEigen hk ht hb]
      simp [eigen]
    have h := poincare hs.le x
    change _ ≤ dirichlet x + _ at h
    rw [h0,zero_add] at h
    simpa [h0] using h
  | succ k ih =>
    rw [throughSucc] at hx hp
    obtain ⟨x,hx',y,hy,rfl⟩ := Submodule.mem_sup.mp hx
    have hpx (z) (hz : z ∈ through N s k) : f ⬝ᵥ z = x ⬝ᵥ z := by
      rw [hp z (Submodule.mem_sup_left hz),add_dotProduct,dotProduct_comm y,
        crossZero hk ht hz hy,add_zero]
    have hpy : f ⬝ᵥ y = y ⬝ᵥ y := by
      rw [hp y (Submodule.mem_sup_right hy),add_dotProduct,crossZero hk ht hx' hy,zero_add]
    have h := ih (by omega) (by omega) _ hx' hpx
    obtain ⟨e1,e2,e3⟩ := blockSplit hk ht hx' hy
    have ey : dirichlet y = eigen N (k+1)*(y ⬝ᵥ y) := by
      rw [dirichlet,blockEigen hk ht hy,dotProduct_smul,smul_eq_mul]
    have ed : dirichlet (x+y) = dirichlet x + dirichlet y := by rw [ey]; exact e2
    have hy0 : 0 ≤ y ⬝ᵥ y := sum_nonneg fun _ _ => mul_self_nonneg _
    rw [ed,e1,e3]
    by_cases hle : k+1 ≤ K
    · rw [min_eq_left hle,Nat.cast_add,Nat.cast_one]
      rw [min_eq_left (by omega : k ≤ K)] at h
      have hk' : (k:ℝ)+1 ≤ N := by exact_mod_cast (show k+1 ≤ N by omega)
      have hN : (N:ℝ) ≤ eigen N (k+1) := by
        unfold eigen
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have e := hlow _ hle y hy hpy
      have hh := mul_le_mul_of_nonneg_right hN hy0
      have hd := mul_nonneg (by positivity : 0 ≤ 2/((K:ℝ)+1)) (dirichletPos hs y)
      linarith
    · rw [min_eq_right (by omega : K ≤ k+1)]
      rw [min_eq_right (by omega : K ≤ k)] at h
      have hk' : (k:ℝ)+1+(k+1) ≤ N := by
        exact_mod_cast (show k+1+(k+1) ≤ N by omega)
      have hK : (K:ℝ) ≤ k := by exact_mod_cast (by omega : K ≤ k)
      have hN : (N:ℝ) ≤ 2/((K:ℝ)+1)*eigen N (k+1) := by
        unfold eigen
        push_cast
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) N),
          mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ (k:ℝ)+1)]
      rw [ey]
      linarith [mul_le_mul_of_nonneg_right hN hy0]

theorem varianceCap {f : ArrayAt N s} (hf : binary f) (hs : s < N)
    (h1 : N ≤ 3*s) (h2 : 3*s ≤ 2*N) (hn : 6*K ≤ N)
    (hi : ∀ i j, influence f i j ≤ ((1/((K:ℝ)+1)^2)/(1+360*(K:ℝ))^K)^2) :
    (N:ℝ)*(N.choose s:ℝ)*(average f * (1-average f)) ≤
      3/((K:ℝ)+1) * dirichlet f := by
  let m := min s (N-s)
  have hm : through N s m = ⊤ :=
    (johnsonSpectrum (k := 0) (Nat.zero_le s) (by omega : 0+s ≤ N)
      0 (Submodule.zero_mem _)).1
  have h := truncate (K := K) f hs (by positivity : 0 < 1/((K:ℝ)+1)^2)
    (fun _ hr _ hy hp => lowEnergy hf hs h1 h2 hn (by positivity) hi hr hy hp)
    (min_le_left s (N-s)) (by omega) f (by rw [hm];exact Submodule.mem_top) (fun _ _ => rfl)
  have he : f ⬝ᵥ f = ∑ S, f S := by
    refine sum_congr rfl fun S _ => ?_
    rcases hf S with e|e <;> simp [e]
  have hc : (0:ℝ) < N.choose s := by exact_mod_cast Nat.choose_pos hs.le
  have e1 : (N:ℝ)*(N.choose s:ℝ)*(average f * (1-average f)) =
      N*(f ⬝ᵥ f) - N*(∑ S, f S)^2 / N.choose s := by
    rw [he,average]; field_simp
  rw [e1]
  have e2 : (min m K:ℕ)*(1/((K:ℝ)+1)^2) + 2/((K:ℝ)+1) ≤ 3/((K:ℝ)+1) := by
    field_simp
    have : ((min m K:ℕ):ℝ) ≤ K := by exact_mod_cast min_le_right m K
    linarith
  unfold m at e2
  linarith [mul_le_mul_of_nonneg_right e2 (dirichletPos hs f)]

end Perm86.P1
