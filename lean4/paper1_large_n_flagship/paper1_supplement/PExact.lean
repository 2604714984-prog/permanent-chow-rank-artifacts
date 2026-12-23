import PBoard
import PProducts
import PDeletion

/-! Section 17(4). A physical second-order derivative cover of the
fourth permanent has minimum size seven over every characteristic-zero field. -/
noncomputable section
namespace Paper1
open PermExit1 MvPolynomial Module

universe u v
variable {K : Type u} [Field K] [CharZero K] {ι : Type v}

theorem lower [Fintype ι] (L : ι → Parent K 4) (h : Cover L) :
    7 ≤ Fintype.card ι := by
  by_contra! small
  obtain ⟨p,hp,hne,hle⟩ := saturation L h (perm_four_dim K) (by omega)
  have hge := perm_four_rank hp hne
  omega

/-- The ordinary derivative-cover problem, with both existence and minimality. -/
theorem exact_seven (K : Type u) [Field K] [CharZero K] :
    IsLeast {m : ℕ | HasCover K 4 m} 7 := by
  refine ⟨upper_by_deletion K,?_⟩
  rintro m ⟨L,h⟩
  simpa only [Fintype.card_fin] using lower L h

/-- An entirely coordinate form of Section 17(4). The factors may use
all sixteen cells. The inner inequality is subspace inclusion, and
different products may be differentiated in different directions. -/
theorem exact_seven_raw (K : Type u) [Field K] [CharZero K] :
    IsLeast {m : ℕ | ∃ L : Fin m → Fin 4 → (Fin 4 × Fin 4) → K,
      Submodule.span K (Set.range fun gh : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) =>
        pderiv gh.1 (pderiv gh.2
          (∑ σ : Equiv.Perm (Fin 4), ∏ a, X (a,σ a) : MvPolynomial (Fin 4 × Fin 4) K))) ≤
      ⨆ i, Submodule.span K (Set.range fun gh : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) =>
        pderiv gh.1 (pderiv gh.2
          (∏ t, ∑ g, L i t g • X g : MvPolynomial (Fin 4 × Fin 4) K)))} 7 :=
  exact_seven K

end Paper1
