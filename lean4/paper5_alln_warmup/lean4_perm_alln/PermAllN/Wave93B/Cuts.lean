module
public import PermAllN.Wave93B.Tail23
public import PermAllN.Wave93B.Strong
public import PermAllN.Wave93B.SelectTwelve
public import PermAllN.Wave93B.FromTwelve
public import PermAllN.Wave93B.Necessary

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    {w : I → K} {L : I → Parent K 11} {m : ℕ}

theorem limits23 (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (hb : (univ \ P).card ≤ 23) : limits L P 0 0 2 210 :=
  ⟨bound_11_23_1 h hw hl P hb,bound_11_23_2 h hw hl P hb,
    bound_11_23_3 h hw hl P hb,bound_11_23_4 h hw hl P hb⟩

theorem cut23_split (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (hy : ∀ i ∈ P, 47 ≤ y (L i)) (hb : (univ \ P).card ≤ 23) :
    1022 ≤ Fintype.card I ∧ (Regular L P ∨ 153 ≤ b L P 2 → 1024 ≤ Fintype.card I) := by
  obtain ⟨i,hi⟩ := nonempty_prefix (by decide) h P (by rw [Dn_11];omega)
  have := (hy i hi).trans (prefix_two L P hi)
  have := sources11 h P
  have := cap11 h hw hl P
  have := prefix47 P hy
  have e := limits23 h hw hl P hb
  unfold limits at e
  refine ⟨by omega,?_⟩
  rintro (hs|hs)
  · have hd (i) (hi : i ∈ P) : Nat.choose 11 2 - y (L i) ≤ 8 := by
      rw [show Nat.choose 11 2 = 55 by decide]
      have := hy i hi
      omega
    have h1 : 72 * a L P 1 ≤ 5 * b L P 3 := five_prefix (j := 1) (by omega) P hd hs
    have h2 : 329 * a L P 2 ≤ 55 * b L P 4 := five_prefix (j := 2) (by omega) P hd hs
    omega
  omega

theorem Perm11_tail23 (T : Table K 11 m) (h : TrueTable T.w T.L) (hb : below T 47 ≤ 23) :
    1022 ≤ m ∧ (Regular (parents T) (high (parents T) 47) ∨
      153 ≤ b (parents T) (high (parents T) 47) 2 → 1024 ≤ m) := by
  obtain ⟨ht,hw,hl,hm⟩ := reduced T h
  obtain ⟨ha,hb'⟩ := cut23_split ht hw hl _ (high_y _ _) hb
  exact ⟨ha.trans hm,fun hv => (hb' hv).trans hm⟩

theorem Perm12_tail104_regular (T : Table K 12 m) (h : TrueTable T.w T.L)
    (hb : below T 58 ≤ 104) (hs : Regular (parents T) (high (parents T) 58)) : 2048 ≤ m := by
  obtain ⟨ht,hw,hl,hm⟩ := reduced T h
  exact (threshold58 ht hw hl _ (Nat.eq_zero_of_le_zero (bound_12_104_1 ht hw hl _ hb))
    (selected3 ht hw hl _ hb) (rates58_regular _ (high_y _ _) hs)).trans hm

theorem Perm11_highY_split (T : Table K 11 m) (h : TrueTable T.w T.L)
    (hy : ∀ i, Live T i → Nat.choose 11 2 - y (T.L i) ≤ 8) :
    1022 ≤ m ∧ (Regular (parents T) univ ∨ 143 ≤ b (parents T) univ 2 → 1024 ≤ m) := by
  obtain ⟨ht,hw,hl,hm⟩ := reduced T h
  have hh (i : active T) (_ : i ∈ (univ : Finset (active T))) : 47 ≤ y (parents T i) := by
    have e := hy i ((active_iff T _).mp i.property)
    rw [show Nat.choose 11 2 = 55 by decide] at e
    unfold parents;omega
  obtain ⟨ha,hb⟩ := cut23_split ht hw hl univ hh (by simp)
  refine ⟨ha.trans hm,?_⟩
  rintro (hs|hs)
  · exact (hb (.inl hs)).trans hm
  have := sources11 ht univ
  have := cap11 ht hw hl univ
  have := prefix47 univ hh
  have hz (j : ℕ) (hj : j=1 ∨ j=2 ∨ j=3 ∨ j=4) : residual (parents T) univ j = 0 := by
    have e := pool ht hw hl univ (b := 0) (by simp) (by decide : 6+5=11) (by decide) (by decide)
    have e' := pool ht hw hl univ (b := 0) (by simp) (by decide : 5+6=11) (by decide) (by decide)
    simp only [arm_add,arm_one,arm_zero,zero_mul] at e e'
    norm_num only [Nat.reduceSub,Nat.reduceAdd] at e e'
    rcases hj with rfl|rfl|rfl|rfl <;> omega
  have := hz 1 (by omega)
  have := hz 2 (by omega)
  have := hz 3 (by omega)
  have := hz 4 (by omega)
  omega

theorem polynomial_eight_from_12 {m : ℕ} (hn : 12 ≤ n)
    (c : Fin m → K) (L : Fin m → Fin n → (Fin n × Fin n) → K)
    (h : (∑ a, c a • ∏ i, ∑ e, L a i e • MvPolynomial.X e :
        MvPolynomial (Fin n × Fin n) K) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, MvPolynomial.X (i, σ i))
    (hy : ∀ a, c a ≠ 0 → (∀ i, L a i ≠ 0) → n.choose 2 - y (L a) ≤ 8) :
    2^(n-1) ≤ m := by
  refine Pencil_HighY_from_12 hn (⟨c,L⟩ : Table K n m) ?_ (fun i hi => hy i hi.1 hi.2)
  apply Subtype.ext
  simp only [PermExit1.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    term_apply,linear_apply,target_apply]
  exact h

end PermAllN.Wave93B

