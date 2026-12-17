module
public import PermAllN.Wave93.Separated

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable [CharZero K] {m : ℕ}

theorem FullOrThin_AllN (hn : 2 ≤ n) (T : Table K n m) (h : TrueTable T.w T.L)
    (hp : ∀ i, Live T i → n.choose 2 ≤ y (T.L i) ∨ Thin (T.L i)) : 2^(n-1) ≤ m := by
  classical
  obtain ⟨ht,hw,_,hm⟩ := reduced T h
  let S := univ.filter (fun i : active T => Thin (T.L i))
  refine (mixed_full_thin hn ht hw S (fun i hi => (mem_filter.mp hi).2) ?_).trans hm
  intro i hi
  exact (hp i ((active_iff T _).mp i.property)).resolve_right
    (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem JA93_GK_AllN (hn : 2 ≤ n) (T : Table K n m) (h : TrueTable T.w T.L)
    (hp : ∀ i, Live T i → Separated true (T.L i) ∨ Separated false (T.L i) ∨ Power (T.L i)) :
    2^(n-1) ≤ m := by
  apply FullOrThin_AllN hn T h
  intro i hi
  rcases hp i hi with hs|hs|hs
  · exact .inl (separated_full hs hi.2)
  · exact .inl (separated_full hs hi.2)
  exact .inr (power_thin hs)

theorem polynomial_GK (hn : 2 ≤ n)
    (c : Fin m → K) (L : Fin m → Fin n → (Fin n × Fin n) → K)
    (h : (∑ a, c a • ∏ i, ∑ e, L a i e • MvPolynomial.X e :
        MvPolynomial (Fin n × Fin n) K) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, MvPolynomial.X (i, σ i))
    (hp : ∀ i, c i ≠ 0 → (∀ b, L i b ≠ 0) →
      Separated true (L i) ∨ Separated false (L i) ∨ Power (L i)) : 2^(n-1) ≤ m := by
  refine JA93_GK_AllN hn (⟨c,L⟩ : Table K n m) ?_ (fun i hi => hp i hi.1 hi.2)
  apply Subtype.ext
  simp only [PermExit1.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    term_apply,linear_apply,target_apply]
  exact h

end PermAllN.Wave93
