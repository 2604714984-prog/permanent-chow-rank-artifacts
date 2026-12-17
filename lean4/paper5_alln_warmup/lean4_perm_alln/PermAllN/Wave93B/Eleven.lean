module
public import PermAllN.Wave93B.WeakSlice
public import PermAllN.Wave93B.Limit
public import PermAllN.Wave93B.Necessary

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

open _root_.PermAllN.Wave93B.Star
variable {K I : Type*} [Field K] [CharZero K] [Fintype I]

set_option maxHeartbeats 1000000 in
theorem even11 {L : I → Parent K 11} (P : Finset I) (hy : ∀ i ∈ P, 47 ≤ y (L i)) :
    42*a L P 2 + 7*a L P 4 ≤ 7*b L P 4 + 5*b L P 6 := by
  apply sum_double (j:=2) P hy
  intro i S hi
  norm_num only [Nat.reduceAdd]
  have hh : 47 ≤ (leaders (Y (L i))).card := by rw [leaders_card];exact hi
  have ht : Nat.choose 11 2 - (leaders (Y (L i))).card ≤ 8 := by
    rw [show Nat.choose 11 2=55 by decide];omega
  have h6 : 7*inp L S i 4 ≤ 5*outp L S i 6 := by
    have h := graph47 (j:=4) (u:=7) (v:=5) (by unfold Price47;omega)
      (fun _ h => leader_size h) (fun _ h => leader_size h) (fun _ h => leader_size h)
      (physical_cover L S i 4) hh
    rwa [leaders_card,leaders_card] at h
  by_cases he : 1*outp L S i 4 < 6*inp L S i 2
  · have hlt : inp L S i 2 < 55 := by
      by_contra! h
      have h' : 330 ≤ outp L S i 4 := full_four L S i (by decide) h
      have h'' : inp L S i 2 ≤ 55 :=
        (Submodule.finrank_le _).trans (layer_finrank K 11 2).le
      omega
    have hex : ¬Ordinary (leaders (Y (L i))) := by
      intro ho
      have h : 329*inp L S i 2 ≤ 55*outp L S i 4 := by
        have h := five_growth (j:=2) (u:=329) (v:=55) (by omega) (fun _ h => leader_size h)
          (fun _ h => leader_size h) (fun _ h => leader_size h) (physical_cover L S i 2) ht ho
        rwa [leaders_card,leaders_card] at h
      omega
    obtain ⟨t,B,ht',hb,hH⟩ := missing8 (fun _ h => leader_size h) ht hex
    obtain ⟨ha,h4,h6',_⟩ := weak_slice L S i (by omega) ht' hb hH he
    rw [hb] at h6'
    norm_num [Nat.choose] at ha h4 h6'
    omega
  omega

theorem rates47_proved {L : I → Parent K 11} (P : Finset I) (hy : ∀ i ∈ P, 47 ≤ y (L i)) :
    rates47 L P := by
  have := odd11 P hy
  have := even11 P hy
  unfold rates47
  omega

theorem Perm11_23 {m : ℕ} (T : Table K 11 m) (h : TrueTable T.w T.L)
    (hb : below T 47 ≤ 23) : 1024 ≤ m := by
  obtain ⟨ht,hw,hl,hm⟩ := reduced T h
  let P := high (parents T) 47
  change (univ \ P).card ≤ 23 at hb
  have hp := nonempty_prefix (by decide) ht P (by rw [Dn_11];omega)
  exact ((threshold47 ht hw hl P hp (high_y _ _)).1 (limits_11_23 ht hw hl P hb)
    (rates47_proved P (high_y _ _))).trans hm

theorem Pencil_HighY_Closure_AllN {n m : ℕ} (hn : 11 ≤ n) (T : Table K n m)
    (h : TrueTable T.w T.L) (hy : ∀ i : Fin m, Live T i → n.choose 2 - y (T.L i) ≤ 8) :
    2 ^ (n - 1) ≤ m := by
  rcases hn.eq_or_lt with rfl|hn
  · apply Perm11_23 T h
    have hh : high (parents T) 47 = univ := by
      apply eq_univ_of_forall
      intro i
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      have e := hy i ((active_iff T _).mp i.property)
      rw [show Nat.choose 11 2 = 55 by decide] at e
      unfold parents
      omega
    simp [below,hh]
  exact Pencil_HighY_from_12 hn T h hy

theorem polynomial_eight_from_11 {n m : ℕ} (hn : 11 ≤ n)
    (c : Fin m → K) (L : Fin m → Fin n → (Fin n × Fin n) → K)
    (h : (∑ a, c a • ∏ i, ∑ e, L a i e • MvPolynomial.X e :
        MvPolynomial (Fin n × Fin n) K) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, MvPolynomial.X (i, σ i))
    (hy : ∀ a, c a ≠ 0 → (∀ i, L a i ≠ 0) → n.choose 2 - y (L a) ≤ 8) :
    2^(n-1) ≤ m := by
  refine Pencil_HighY_Closure_AllN hn (⟨c,L⟩ : Table K n m) ?_ (fun i hi => hy i hi.1 hi.2)
  apply Subtype.ext
  simp only [PermExit1.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    term_apply,linear_apply,target_apply]
  exact h

end PermAllN.Wave93B
