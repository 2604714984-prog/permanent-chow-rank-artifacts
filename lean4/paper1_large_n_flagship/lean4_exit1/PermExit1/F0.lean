module

public import PermExit1.Products
public import PermExit1.Differential

/-! Physical tables and the graded differential action. -/
@[expose] public section
noncomputable section
namespace PermExit1

variable {K : Type*} [Field K] {n : ℕ}

def Ann (F : Hom K n n) (j : ℕ) (hj : j ≤ n) : Submodule K (Op K n j) :=
  LinearMap.ker ((diff hj).flip F)

def IP (K : Type*) [Field K] (n j : ℕ) (hj : j ≤ n) := Ann (target K n) j hj

def IF {ι : Type*} (L : ι → Parent K n) (E : Finset ι) (j : ℕ) (hj : j ≤ n) :=
  ⨅ i ∈ E, Ann (term (L i)) j hj

def J_phys (K : Type*) [Field K] (n : ℕ) (n2 : 2 ≤ n) := IP K n 2 n2

theorem mem_Ann (F : Hom K n n) {j : ℕ} (hj : j ≤ n) (a : Op K n j) :
    a ∈ Ann F j hj ↔ act a.val F.val = 0 := by
  rw [Ann, LinearMap.mem_ker, ← Subtype.val_inj]
  rfl

open scoped Classical in
theorem table_all_iff {ι : Type*} [Fintype ι] (w : ι → K) (L : ι → Parent K n) :
    TrueTable w L ↔ ∀ α : Idx n,
      (∑ i, w i * (∑ f : Fin n → Cell n with counts f = α, ∏ t, L i t (f t))) =
      if Match α then 1 else 0 := by
  refine ⟨fun h α => ?_, fun h => (table_iff w L).mpr fun α _ => h α⟩
  have he := congrArg (fun p : Hom K n n => p.val.coeff α)
    (show PermExit1.eval w L = target K n from h)
  simpa only [PermExit1.eval, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, coeff_term, coeff_target] using he

end PermExit1
