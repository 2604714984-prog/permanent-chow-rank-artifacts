module

public import PermExit1P2.FourEdge
public import PermExit1P2.FourPlan
public import PermExit1P1.JohnsonBounds

@[expose] public section
noncomputable section
namespace Perm86.P2.Bill
open Finset Matrix
variable {m s : ℕ}

def binaryLayer (f : Flags m → ℝ) (s : ℕ) : P1.ArrayAt m s := fun S => f S.val

theorem layerSum (f : Flags m → ℝ) (s : ℕ) :
    (∑ S : P1.Slice m s, f S.val) = ∑ S ∈ Swap.all m s, f S := by
  let e := layerWords m s
  have h := e.sum_comp (fun S => f S.val)
  rw [← attach_eq_univ,sum_attach _ f] at h
  exact h

theorem rateEq (f : Flags m → ℝ) (s : ℕ) :
    P1.average (binaryLayer f s) = Swap.rate m s f := by
  unfold P1.average binaryLayer Swap.rate Swap.volume
  rw [layerSum]

theorem influenceEq (f : Flags m → ℝ) (s : ℕ) (hf : ∀ S, f S=0 ∨ f S=1) (i j : Fin m) :
    P1.influence (binaryLayer f s) i j = Swap.influence s f i j := by
  unfold P1.influence Swap.influence Swap.changeCount dotProduct
  rw [← layerSum]
  congr 1
  apply sum_congr rfl
  intro S _
  change (f S.val-f (Swap.exchange i j S.val))*(f S.val-f (Swap.exchange i j S.val)) = _
  rcases hf S.val with a|a <;> rcases hf (Swap.exchange i j S.val) with b|b <;> norm_num [a,b]

theorem edgeEnergy (f : Flags m → ℝ) (hf : ∀ S, f S=0 ∨ f S=1)
    (hs : s < m) (S T : P1.Slice m s) :
    f S.val * (P1.laplacian m s S T * (f T.val - f S.val)) =
      if Swap.edge S.val T.val then max (f S.val - f T.val) 0 else 0 := by
  rw [P1.johnsonEntry hs]
  by_cases he : S = T
  · subst T;simp
  have g := card_sdiff_add_card S.val T.val
  have g' := card_sdiff_add_card T.val S.val
  rw [T.property] at g
  rw [S.property,union_comm] at g'
  have h : Swap.edge S.val T.val ↔ (S.val ∪ T.val).card = s+1 := by
    unfold Swap.edge
    omega
  rw [ite_eq_right he]
  simp only [h]
  split
  · rcases hf S.val with a|a <;> rcases hf T.val with b|b <;> norm_num [a,b]
  simp

theorem edgeSum (f : Flags m → ℝ) (hf : ∀ S, f S=0 ∨ f S=1)
    (hs : s < m) (S : P1.Slice m s) :
    f S.val * (P1.laplacian m s *ᵥ binaryLayer f s) S =
      ∑ T ∈ Swap.all m s, if Swap.edge S.val T then max (f S.val-f T) 0 else 0 := by
  have h := congrFun (P1.blockEigen (Nat.zero_le s) (by omega : 0+s ≤ m) (P1.degreeZero hs.le)) S
  have z : ∑ T, P1.laplacian m s S T = 0 := by
    simpa [P1.eigen,mulVec,dotProduct] using h
  rw [← layerSum]
  simp_rw [← edgeEnergy f hf hs]
  rw [← Finset.mul_sum]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,z,zero_mul,sub_zero]
  rfl

theorem exitEq (f : Flags m → ℝ) (hf : ∀ S, f S=0 ∨ f S=1)
    (h : 0 < s) (hs : s < m) :
    P1.exitRate (binaryLayer f s) = Swap.beta m s f := by
  have a : P1.dirichlet (binaryLayer f s) = Swap.exitCount (Swap.all m s) f := by
    rw [P1.dirichlet,dotProduct,Swap.exitCount,← layerSum]
    exact sum_congr rfl fun S _ => edgeSum f hf hs S
  have p : 0 < (m.choose s:ℝ) := by exact_mod_cast Nat.choose_pos hs.le
  have q : 0 < (m:ℝ)-s := sub_pos.mpr (by exact_mod_cast hs)
  change _ = Swap.exitCount (Swap.all m s) f / (m.choose s*s*↑(m-s:ℕ):ℝ)
  rw [← a,P1.exitIdentity _ hs h,Nat.cast_sub hs.le]
  field_simp

def triple (k : ℕ) (x H : ℝ) :=
  if t : 0 < x ∧ x ≤ 1/2 ∧ 0 ≤ H then P1.chosenTriple k x H t else (1,1,3)

def johnsonSource (src : P2NumericInterface) : P2NumericInterface :=
  {src with johnsonTriple := triple}

theorem johnsonNumbers (src : P2NumericInterface) : JohnsonNumbers (johnsonSource src) := by
  intro k x H a b c
  have t : 0 < x ∧ x ≤ 1/2 ∧ 0 ≤ H := ⟨a,b,c.le⟩
  have q := P1.part1_5 k x H t
  simp only [johnsonSource,triple,dite_eq_left t]
  exact ⟨q.1,q.2.1,q.2.2.1⟩

theorem johnson (src : P2NumericInterface) : Four.Johnson (johnsonSource src) := by
  intro k x H a b c _
  have t : 0 < x ∧ x ≤ 1/2 ∧ 0 ≤ H := ⟨a,b,c.le⟩
  have q := (P1.part1_5 k x H t).2.2.2
  simp only [johnsonSource,triple,dite_eq_left t]
  intro m hm s h hs l u f hf r z d
  obtain ⟨i,j,ne,hi⟩ := (q m hm s h hs l u).2 (binaryLayer f s) (fun S => hf S.val)
    (by rw [rateEq];exact r) (by rw [rateEq];exact z) (by rw [exitEq f hf h hs];exact d)
  exact ⟨i,j,ne,hi.trans_eq (influenceEq f s hf i j)⟩

end Perm86.P2.Bill
