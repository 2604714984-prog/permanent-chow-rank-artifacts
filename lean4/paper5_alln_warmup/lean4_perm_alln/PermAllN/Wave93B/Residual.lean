module
public import PermAllN.Wave93B.Restriction
public import PermAllN.Wave93B.SupportsTable

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
  {L : I → Parent K n} {w : I → K}

theorem tail_arm (h : TrueTable w L) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (t : ℕ) (hn : t ≤ n) (ht : 2*t ≤ n+2) :
    arm (fun u => residual L P (n-u)) t ≤ a L (univ \ P) t := by
  have hh (u : ℕ) (hu : u ≤ n) :
      residual L P (n-u) ≤ a L (univ \ P) u - b L (univ \ P) u := by
    have := residual_dual h P (Nat.sub_le n u)
    rwa [Nat.sub_sub_self hu] at this
  induction t using Nat.twoStepInduction with
  | zero => rw [arm_zero];exact (hh 0 hn).trans (Nat.sub_le ..)
  | one => rw [arm_one];exact (hh 1 hn).trans (Nat.sub_le ..)
  | more j ih _ =>
    rw [arm_add]
    have hz : a L ∅ j = 0 := by
      have e := (Submodule.finrank_le ((W L j).map (project (∅ : Finset I))))
      rw [ambient_dim,Fintype.card_coe,card_empty,zero_mul] at e
      exact Nat.eq_zero_of_le_zero e
    have he := extension_pay hl (empty_subset (univ \ P)) j (by omega)
    have ho := (prefix_order L (univ \ P) (j+2)).1
    have := ih (by omega) (by omega)
    have := hh _ hn
    omega

theorem pool (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) {b k t : ℕ} (hb : (univ \ P).card ≤ b) (he : k+t=n)
    (ht : 2*t ≤ n+2) (hk : 2*k ≤ n+2) :
    arm (fun u => residual L P (n-u)) t + arm (residual L P) k ≤ b * n.choose t + residual L P k := by
  have e := (tail_cap h hw P he).trans (Nat.mul_le_mul_right _ hb)
  have := tail_arm h hl P t (by omega) ht
  have := tail_lower h hl P k hk
  have := (prefix_equations h P k).2.2
  omega

omit [DecidableEq I] in
theorem floor_board (h : TrueTable w L) (P : Finset I) {j k t p q x R s : ℕ}
    (hj : j+k=n) (hr : R ≤ residual L P j)
    (ht : t ≤ k) (hp : 0 < p) (hq : p ≤ q) (hx : 0 < x)
    (he : Supports n k t p q x)
    (hb : s^q * (x^2)^p < (cascade n k t x ^ 2)^q * R^p) :
    s+1 ≤ residual L P (n-t) := by
  have hc : R ≤ (cornersB (chartSpace L P j k)).card := by rw [cornersB_card,chart_dim h _ hj];exact hr
  exact (board_cut ht hp hq hx he hb board_sizes hc).trans (descend_card h P hj ht)

end PermAllN.Wave93B

