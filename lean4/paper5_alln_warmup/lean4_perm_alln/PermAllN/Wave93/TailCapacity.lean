module
public import PermAllN.Wave93.TailPayment
public import PermAllN.Wave93.TailOrtho

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

theorem tail_arithmetic {m r S U B C A Z : ℕ} (hr : r ≤ m)
    (hA : r*A ≤ m*Z) (hS : S + Z ≤ A + B) (hU : A + U ≤ m*C) :
    m*S + (m-r)*U ≤ m*B + (m-r)*(m*C) := by
  have hs := Nat.mul_le_mul_left m hS
  have hu := Nat.mul_le_mul_left (m-r) hU
  have e : (m-r)*A + r*A = m*A := by rw [← add_mul,Nat.sub_add_cancel hr]
  rw [mul_add,mul_add] at hs
  rw [mul_add] at hu
  omega

variable [Fintype I] [DecidableEq I] [CharZero K] {L : I → Parent K n} {w : I → K}

theorem tail_capacity (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) {t k : ℕ} (he : k+t=n) (ht : 2*t ≤ n+2) (hk : 2*k ≤ n+2)
    (r : ℕ) (hr : r ≤ (univ \ P).card) :
    let T := univ \ P
    let m := T.card
    ∃ Q ⊆ T, Q.card = r ∧ r * a L T t ≤ m * a L Q t ∧
      m * subtotal L T t + (m-r) * tailM L P k ≤
        m * subtotal L Q t + (m-r) * (m * n.choose t) ∧
      m * subtotal L T t + (m-r) * reverseCost L P k ≤
        m * subtotal L Q t + (m-r) * (m * n.choose t) := by
  intro T m
  obtain ⟨Q,hq,hc,h₁⟩ := select_r (W L t) T r hr
  have h₂ := extension_arm h hl hq t ht
  have h₃ := tail_cap h hw P he
  have h₄ := tail_arithmetic hr h₁ h₂ h₃
  exact ⟨Q,hq,hc,h₁,h₄,(Nat.add_le_add_left (Nat.mul_le_mul_left _ (reverse_le h hl P k hk)) _).trans h₄⟩

omit [Fintype I] [DecidableEq I] in
theorem TrueTable_tail_capacity {m : ℕ} (A : Table K n m) (h : TrueTable A.w A.L)
    (P : Finset (active A)) {t k : ℕ} (he : k+t=n) (ht : 2*t ≤ n+2) (hk : 2*k ≤ n+2)
    (r : ℕ) (hr : r ≤ (univ \ P).card) :
    let L := parents A
    let T := univ \ P
    let N := T.card
    ∃ Q ⊆ T, Q.card = r ∧ r * a L T t ≤ N * a L Q t ∧
      N * subtotal L T t + (N-r) * tailM L P k ≤
        N * subtotal L Q t + (N-r) * (N * n.choose t) ∧
      N * subtotal L T t + (N-r) * reverseCost L P k ≤
        N * subtotal L Q t + (N-r) * (N * n.choose t) := by
  obtain ⟨ht',hw,hl,_⟩ := reduced A h
  exact tail_capacity ht' hw hl P he ht hk r hr

end PermAllN.Wave93
