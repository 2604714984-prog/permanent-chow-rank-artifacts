module
public import PermAllN.Wave93.Growth

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable [Fintype I] [LinearOrder I] [CharZero K] {w : I → K} {L : I → Parent K n}

omit [LinearOrder I] in
theorem enough_first (h : TrueTable w L) (hn : 1 ≤ n) (hg : Grows L 1) : Enough L 3 := by
  apply enough_step h 1 hn hg
  have he := width_lower h 1
  rw [Enough,arm_one,← pow_two]; omega

omit [LinearOrder I] in
theorem from_low (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hn : 4 ≤ n)
    (h₂ : Enough L 2) (h₃ : n%2=1 → Enough L 3)
    (hg : ∀ j, 2 ≤ j → 2*j+2 ≤ n → (j%2=1 → n%2=1) → Grows L j) :
    2^(n-1) ≤ Fintype.card I := by
  let k := if n%2=0 then 2*(n/4) else n/2
  let l := n-k
  have hk : k+l=n := by unfold l k; split <;> omega
  have hk' : 2*k ≤ n+2 ∧ 2*l ≤ n+2 ∧ (n%2=0 → k%2=0 ∧ l%2=0) := by
    unfold l k; split <;> omega
  have aux (e) (ha : e ≤ n) (hb : 2*e ≤ n+2) (hc : n%2=0 → e%2=0) : Enough L e :=
    enough_arm h e ha h₂ (fun he => h₃ (by omega))
      (fun j hj he hp => hg j hj (by omega) (by omega))
  exact close_arms h hw (by omega) hk (aux k (by omega) hk'.1 (fun e => (hk'.2.2 e).1))
    (aux l (by omega) hk'.2.1 (fun e => (hk'.2.2 e).2))

omit [LinearOrder I] in
theorem some_parent (h : TrueTable w L) : Nonempty I := by
  by_contra! hh
  have he := (width_lower h 0).trans (width_cap L _)
  simp [Fintype.card_eq_zero] at he

theorem small_defect (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hn : 2 ≤ n)
    (hy : ∀ i, n.choose 2 - y (L i) ≤ if n%2=0 then 4 else 2) :
    2^(n-1) ≤ Fintype.card I := by
  by_cases hs : n < 5
  · have := bound_table hn h
    interval_cases n
    · rw [Dn_2] at this; exact this
    · rw [Dn_3] at this; exact this
    · rw [Dn_4] at this; exact this
  obtain ⟨i⟩ := some_parent h
  refine from_low h hw (by omega) (enough_two h i ?_) ?_ ?_
  · by_cases ev : n%2=0
    · have he : 15 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega : 6 ≤ n)
      have := hy i; rw [ite_eq_left ev] at this; omega
    have he : 10 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega : 5 ≤ n)
    have := hy i; rw [ite_eq_right ev] at this; omega
  · intro hn'
    exact enough_first h (by omega) (match_growth L 1 (by omega) fun i => by simpa [hn'] using hy i)
  · intro j hj he _
    exact match_growth L j he fun i => (hy i).trans (by split <;> omega)

omit [Fintype I] [LinearOrder I] in
theorem SmallDefect_AllN {m : ℕ} (hn : 2 ≤ n) (T : Table K n m)
    (h : TrueTable T.w T.L)
    (hy : ∀ i, Live T i → n.choose 2 - y (T.L i) ≤ if n%2=0 then 4 else 2) :
    2^(n-1) ≤ m := by
  obtain ⟨ht,hw,_,hm⟩ := reduced T h
  exact (small_defect ht hw hn (fun i => hy i ((active_iff T _).mp i.property))).trans hm

end PermAllN.Wave93
