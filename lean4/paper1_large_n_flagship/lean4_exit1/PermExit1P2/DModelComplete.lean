module

public import PermExit1P2.DModelJohnson
public import PermExit1P2.DModelPlanAll

@[expose] public section
noncomputable section
namespace Perm86.P2.Bill
universe u

theorem completePlan (src : P2NumericInterface) :
    ∃ p : NumericPlan (Physical.withTrace (johnsonSource src)),
      (∀ n h, (p.at n h).C_ret = Link.charge p.end) ∧
      ∃ N ≥ p.N, ∀ n ≥ N, ∃ a : LocalNumeric p n, Link.prepared.{u} a ∧
        finePaid a.all.quad.sel.tree.threeFine ∧ finePaid a.all.quad.sel.tree.longFine ∧
        coarsePaid a.coarse :=
  assembled.{u} (johnsonSource src) (johnsonNumbers src) (johnson src)

end Perm86.P2.Bill
