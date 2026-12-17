module

public import PermExit1P2.RateFinite

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Starting Quad Filter
open scoped Topology

variable {z : EndPlan src}

def cap {h : 3 ≤ b} (p : FixedDegreePlan src b h) := (p.fine p.N le_rfl).caps.K

theorem budgetAt (a : QuadScale n z) :
    budget a = 2*cap a.sel.tree.long+4*((z.span.L:ℝ)+3)+8 := by
  unfold budget TreeScale.longFine cap
  rw [(a.sel.tree.long.uniform n a.sel.tree.long.N _ le_rfl).1]

def paid (r : ReturnScale n z) :=
  ∀ S ≤ siteBudget z, allowance r.quad (S+setEnvelope z (sizeRate z) n) ≤
    (2/n:ℝ)*unitCost z*S+r.residual/n

theorem pays (r : ReturnScale n z)
    (h : rootLog n * extraCost z r.quad.C_quad (budget r.quad)
      (width z r.quad.sel.tree.opening.data.T n) n ≤ r.C_ret) :
    paid r := by
  intro S hs
  have hl : 0 < log n := by linarith [r.quad.sel.tree.raised.logHuge]
  have hn : 0 < (n:ℝ) := by
    exact_mod_cast (show 0 < n by have := r.quad.sel.tree.time.1;omega)
  have h₁ := (le_div_iff₀ (by positivity : 0 < √(log n))).mpr
    (by rw [mul_comm];exact h : extraCost z r.quad.C_quad (budget r.quad)
      (width z r.quad.sel.tree.opening.data.T n) n * √(log n) ≤ r.C_ret)
  have h₂ : r.C_ret / √(log n) ≤ r.residual := by
    rw [← mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by linarith [r.positive.1])
    unfold ReturnScale.exception tailCap power
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_trans
      (le_add_of_nonneg_right (by positivity))
      (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))))
  have y := (finite r.quad hs).trans (add_le_add le_rfl (h₁.trans h₂))
  apply le_of_mul_le_mul_left _ hn
  exact y.trans_eq (by field_simp)

theorem payEventually (p : NumericPlan src)
    (h : rate p.end < (p.at p.N le_rfl).C_ret) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : p.N ≤ n, paid (p.at n hn) := by
  let r := p.at p.N le_rfl
  have y := costLimit p.end r.quad.C_quad (budget r.quad) r.quad.sel.tree.opening.data.T
  filter_upwards [y.eventually (gt_mem_nhds h)] with n k hn
  apply pays
  obtain ⟨l,_,_,o,_,d,c⟩ := p.uniform n hn
  have t : budget (p.at n hn).quad = budget r.quad := by rw [budgetAt,budgetAt,l]
  rw [d,c,o,t]
  exact k.le
