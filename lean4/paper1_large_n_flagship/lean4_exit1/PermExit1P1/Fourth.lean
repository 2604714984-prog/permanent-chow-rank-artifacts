module

public import PermExit1P1.EdgeEnergy

@[expose] public section

open Finset Matrix Module
noncomputable section
namespace Perm86.P1


open Real
variable {N s k : ℕ}

def sizeFour (x : ArrayAt N s) := √((N.choose s:ℝ)*fourth x)

theorem sizeFourSq (x : ArrayAt N s) :
    sizeFour x ^ 2 = (N.choose s:ℝ)*fourth x :=
  sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by positivity))

theorem crossFourth (x y : ArrayAt N s) :
    (N.choose s:ℝ) * (∑ i, (x i)^2 * (y i)^2) ≤ sizeFour x * sizeFour y := by
  apply le_of_sq_le_sq _ (by unfold sizeFour; positivity)
  rw [mul_pow,mul_pow (sizeFour x),sizeFourSq,sizeFourSq]
  have he := sum_mul_sq_le_sq_mul_sq univ (fun i => (x i)^2) (fun i => (y i)^2)
  simp only [← pow_mul,show 2*2 = 4 by rfl] at he
  rw [show (N.choose s:ℝ)*fourth x*(N.choose s*fourth y) =
    (N.choose s:ℝ)^2*(fourth x*fourth y) by ring]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem fourthStep (hs : s < N) (c : ArrayAt N (k+1)) :
    let x := inc N (k+1) s *ᵥ c
    let g := fun i => inc N k s *ᵥ decCoeff c i
    sizeFour x ≤ x ⬝ᵥ x + 10*∑ i, sizeFour (g i) := by
  intro x g
  let Y := ∑ i, sizeFour (g i)
  let L := ∑ i, ∑ a, (8*x a^2*(g i a)^2+2*(g i a)^4)
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hC : (0:ℝ) < N.choose s := by exact_mod_cast Nat.choose_pos hs.le
  have aux : (N:ℝ)*fourth x ≤ N*L + N*(x ⬝ᵥ x)^2/N.choose s := by
    let u (a) := x a^2
    let v := fun T => ((inc N (k+1) (s+1) *ᵥ c) T)^2
    have h := poincare hs.le u
    have e : u ⬝ᵥ u = fourth x := by
      exact sum_congr rfl fun _ _ => by unfold u; ring
    have e' : (∑ a, u a) = x ⬝ᵥ x := by simp [u,dotProduct,sq]
    rw [e,e'] at h
    apply h.trans
    apply add_le_add_left
    refine (upEnergy hs u v).trans ?_
    apply mul_le_mul (by exact_mod_cast hs : (s:ℝ)+1 ≤ N) _ _
      hN.le
    · unfold L
      rw [sum_comm]
      exact sum_le_sum fun S _ => edgeFourth c S
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
        (by simp only [inc,of_apply]; split <;> norm_num) (sq_nonneg _)
  have hY : 0 ≤ Y := sum_nonneg fun _ _ => sqrt_nonneg _
  have hL : (N.choose s:ℝ)*L ≤ 8*sizeFour x*Y+2*Y^2 := by
    unfold L
    rw [Finset.mul_sum]
    have eY : Y^2 = ∑ i, sizeFour (g i)*Y := by rw [← Finset.sum_mul,pow_two]
    rw [eY, show 8*sizeFour x*Y = ∑ i, 8*sizeFour x*sizeFour (g i) by
      rw [← Finset.mul_sum], Finset.mul_sum (a := (2:ℝ)), ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp only [sum_add_distrib,mul_assoc,← Finset.mul_sum]
    have h1 := crossFourth x (g i)
    have h2 : sizeFour (g i) ≤ Y :=
      single_le_sum (f := fun j => sizeFour (g j)) (fun _ _ => sqrt_nonneg _) (mem_univ i)
    have h3 := sizeFourSq (g i)
    unfold fourth at h3
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ sizeFour (g i) from sqrt_nonneg _)]
  have hxx : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
  have hz : sizeFour x^2 ≤ 8*sizeFour x*Y + 2*Y^2 + (x ⬝ᵥ x)^2 := by
    rw [sizeFourSq]
    refine le_trans ?_ (add_le_add_left hL _)
    field_simp at aux
    linarith
  change sizeFour x ≤ x ⬝ᵥ x + 10*Y
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h)
    (show 0 < sizeFour x + x ⬝ᵥ x + 2*Y by linarith),mul_nonneg hxx hY]

theorem ratioSix {n t : ℕ} (ht : t ≤ n) (h1 : n+2 ≤ 6*(t+1)) (h2 : n+1 ≤ 6*(n+1-t)) :
    (n+2).choose (t+1) ≤ 36*n.choose t := by
  have e : (n+2).choose (t+1) ≤ 6*(n+1).choose t := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < t+1)
    rw [← Nat.add_one_mul_choose_eq]
    exact (Nat.mul_le_mul_right _ h1).trans_eq (by ring)
  have e' : (n+1).choose t ≤ 6*n.choose t := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n+1-t)
    rw [← Nat.choose_mul_succ_eq]
    exact (Nat.mul_le_mul_left _ h2).trans_eq (by ring)
  omega

theorem decTotal (hk : 6*(k+1) ≤ N) (hs : N ≤ 3*s) (ht : 3*s ≤ 2*N)
    {c : ArrayAt N (k+1)} (hc : c ∈ harmonic N (k+1)) :
    let x := inc N (k+1) s *ᵥ c
    let g := fun i => inc N k s *ᵥ decCoeff c i
    ∑ i, g i ⬝ᵥ g i ≤ 36*((k:ℝ)+1)*(x ⬝ᵥ x) := by
  dsimp only
  simp_rw [fun i => inclusionGram (by omega : k ≤ s) (by omega : k+s ≤ N)
    (decHarmonic hc i)]
  rw [← Finset.mul_sum,decSquares,inclusionGram (by omega) (by omega) hc]
  have e : (N-2*k).choose (s-k) ≤ 36*(N-2*(k+1)).choose (s-(k+1)) := by
    convert ratioSix (by omega : s-(k+1) ≤ N-2*(k+1)) (by omega) (by omega) using 2 <;> omega
  have hn : 0 ≤ c ⬝ᵥ c := sum_nonneg fun _ _ => mul_self_nonneg _
  have ec : ((N-2*k).choose (s-k):ℝ) ≤ 36*((N-2*(k+1)).choose (s-(k+1)):ℝ) := by
    exact_mod_cast e
  exact (mul_le_mul_of_nonneg_right ec (show 0 ≤ ((k:ℝ)+1)*(c ⬝ᵥ c) by positivity)).trans_eq
    (by ring)

theorem blockFourth (K : ℕ) (hk : k ≤ K) (hn : 6*K ≤ N)
    (hs : N ≤ 3*s) (ht : 3*s ≤ 2*N) (x : ArrayAt N s) (hx : x ∈ block N s k) :
    sizeFour x ≤ (1+360*(K:ℝ))^k * (x ⬝ᵥ x) := by
  induction k generalizing x with
  | zero =>
    obtain ⟨a,rfl⟩ := constantBlock hx
    rw [pow_zero,one_mul]
    apply le_of_sq_le_sq _ (sum_nonneg fun _ _ => mul_self_nonneg _)
    rw [sizeFourSq]
    simp only [fourth,sum_const,card_univ,sliceCard,nsmul_eq_mul]
    exact le_of_eq (by ring)
  | succ k ih =>
    obtain ⟨c,hc,rfl⟩ := hx
    rw [mulVecLin_apply]
    let x := inc N (k+1) s *ᵥ c
    let g := fun i => inc N k s *ᵥ decCoeff c i
    let B := (1+360*(K:ℝ))^k
    have hb : 1 ≤ B := one_le_pow₀ (by simp)
    have he (i) : sizeFour (g i) ≤ B * (g i ⬝ᵥ g i) :=
      ih (by omega) _ ⟨_,decHarmonic hc i,rfl⟩
    have hsum := sum_le_sum (s := univ) (fun i _ => he i)
    rw [← Finset.mul_sum] at hsum
    have hle := hsum.trans (mul_le_mul_of_nonneg_left (decTotal (by omega) hs ht hc)
      (by linarith : 0 ≤ B))
    refine (fourthStep (by omega : s < N) c).trans ?_
    rw [pow_succ]
    change x ⬝ᵥ x + 10*(∑ i, sizeFour (g i)) ≤ B * (1+360*(K:ℝ)) * (x ⬝ᵥ x)
    have hk' : (k:ℝ)+1 ≤ K := by exact_mod_cast hk
    have hxx : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
    have hm := mul_le_mul_of_nonneg_right hk' (show 0 ≤ B*(x ⬝ᵥ x) by
      exact mul_nonneg (by linarith) hxx)
    linarith [mul_le_mul_of_nonneg_right hb hxx]

theorem johnsonFourth (K : ℕ) (hk : k ≤ K) (hn : 6*K ≤ N)
    (hs : N ≤ 3*s) (ht : 3*s ≤ 2*N) {x : ArrayAt N s} (hx : x ∈ block N s k) :
    fourth x / (N.choose s:ℝ) ≤ ((1+360*(K:ℝ))^K)^2 *
      ((x ⬝ᵥ x) / (N.choose s:ℝ))^2 := by
  have h := (blockFourth K hk hn hs ht x hx).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by simp) hk) (sum_nonneg fun _ _ => mul_self_nonneg _))
  have h' := pow_le_pow_left₀ (by unfold sizeFour; positivity) h 2
  rw [sizeFourSq,mul_pow] at h'
  have hc : (0:ℝ) < N.choose s := by exact_mod_cast Nat.choose_pos (by omega : s ≤ N)
  field_simp
  linarith

end Perm86.P1
