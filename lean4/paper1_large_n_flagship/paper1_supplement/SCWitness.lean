import PermExit1.F3Witness

/-! The witness exists for one parent throughout the full window of
Lemma 49. No position in an ordered family is needed. -/
noncomputable section
namespace Paper1
open PermExit1 PermExit1.F3 Module Finset
set_option maxHeartbeats 1200000

private theorem deletion_window {n p : ℕ} (hn : 1000 ≤ n) (hp : 2*p ≤ n+6)
    (i : ℕ) (hi : i ≤ 5) :
    48^i * n.choose p ≤ 100^i * (n-i).choose p := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := ih (by omega)
    have e := Nat.choose_mul_succ_eq (n-(i+1)) p
    rw [show n-(i+1)+1=n-i by omega] at e
    have s : 48 * (n-i).choose p ≤ 100*(n-(i+1)).choose p := by
      apply le_of_mul_le_mul_right _ (show 0 < n-i by omega)
      have k : 48*(n-i) ≤ 100*(n-i-p) := by omega
      nlinarith only [congrArg (fun x : ℕ => 100*x) e,
        Nat.mul_le_mul_left ((n-i).choose p) k]
    rw [pow_succ,pow_succ]
    calc
      _ = 48*(48^i*n.choose p) := by ring
      _ ≤ 48*(100^i*(n-i).choose p) := Nat.mul_le_mul_left _ h
      _ = 100^i*(48*(n-i).choose p) := by ring
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ s

theorem witness_window {K : Type*} [Field K] [CharZero K] {n p : ℕ}
    (P : Parent K n) (hn : 1000 ≤ n) (lo : n ≤ 2*p+6) (hi : 2*p ≤ n+6)
    (miss : ¬ F3.FullAt P (by omega))
    (big : 100 * finrank K (Phi P p (by omega)) > 99 * n.choose p) :
    ∃ U : Submodule K (Phi P p (by omega)), n.choose p ≤ 100 * n^5 * finrank K U ∧
      ∀ u ∈ U, ∀ f, phi P 1 (by omega) f = 0 →
        ∀ Q : J_phys K n (by omega), markedWord P (by omega) (p+2) (by omega) f
          (quadPhi P (by omega) p (by omega) Q u) = 0 := by
  have h0 : 0 < n.choose p := Nat.choose_pos (by omega)
  have d5 := deletion_window hn hi 5 le_rfl
  have d3 := deletion_window hn (by omega : 2*(p-1) ≤ n+6) 3 (by decide)
  have short : ∀ g ∈ ({1,2,3} : Finset ℕ), 100 * (n-g).choose (p-1) > n.choose p := by
    intro g hg
    simp at hg
    have a := Nat.choose_le_choose (p-1) (by omega : n-3 ≤ n-g)
    have c : n.choose p ≤ 2*n.choose (p-1) := by
      have e := Nat.choose_succ_right_eq n (p-1)
      rw [show p-1+1=p by omega] at e
      apply le_of_mul_le_mul_right _ (show 0 < p by omega)
      nlinarith only [e,Nat.mul_le_mul_left (n.choose (p-1)) (by omega : n-(p-1) ≤ 2*p)]
    omega
  have prod : ∀ e ∈ ({3,5} : Finset ℕ), 100 * (n-e).choose p ≥ 2 * n.choose p := by
    intro e he
    simp at he
    have a := Nat.choose_le_choose p (by omega : n-5 ≤ n-e)
    omega
  obtain ⟨e,he,h,z,nz,hz⟩ := nonzeroWitness P (by omega) miss (by omega) big short
  have le : e ≤ 5 := by simp at he; omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ p by omega)
  exact ⟨witnessSpace P (e+d) (by omega) d z.val,
    witnessDim (by omega) (by omega) le z nz big (prod e he),
    killsSpace P (by omega) (by omega) z hz⟩

end Paper1
