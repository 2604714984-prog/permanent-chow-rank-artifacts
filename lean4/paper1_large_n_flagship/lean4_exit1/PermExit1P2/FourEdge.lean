module

public import PermExit1P2.FourPricing

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Four
open _root_.Perm86.P2.Lex
universe u
variable {K : Type u} [Field K] [CharZero K] {n m s : ℕ} {I : P2BridgeInterface K m}
    {v : CommonNode I s 3} {i : Fin m} {a ε w ξ C : ℝ} {src : P2NumericInterface}

/-- P1.5 的指标函数分支。三元组与数值选择使用相同的源。 -/
def Johnson (src : P2NumericInterface) : Prop :=
  ∀ (k : ℕ) (x H : ℝ), 0 < x → x ≤ 1/2 → 0 < H → 2*H/((k:ℝ)+1)<x*(1-x)/2 →
    let triple := src.johnsonTriple k x H
    ∀ (m : ℕ), triple.2.2 ≤ m → ∀ (s : ℕ), 0 < s → s < m →
    1/3 ≤ (s:ℝ)/m → (s:ℝ)/m ≤ 2/3 →
    ∀ f : Flags m → ℝ, (∀ S, f S=0 ∨ f S=1) →
    x ≤ Swap.rate m s f → Swap.rate m s f ≤ 1-x → Swap.beta m s f ≤ H/m →
    ∃ i j, i ≠ j ∧ triple.2.1 ≤ Swap.influence s f i j

theorem shifted (h : ParentAndRepinLoss v i ε)
    (gap : density (v.Y 3)-density (v.Y 0) ≤ C/n) (he : ε ≤ 1/(n:ℝ)) :
    density (v.Y 1)-density (v.Y 0) ≤ (C+2)/n ∧ fee v ε ≤ (C+10)/n := by
  have l := h.parent 1 (by decide)
  have r := h.parent 2 (by decide)
  unfold fee
  simp only [div_eq_mul_inv] at gap he ⊢
  constructor <;> linarith

theorem selectSite (p : FourScale src n a ξ C) (hp : priced p) (jlaw : Johnson src)
    (f : coefficients I s) (law : Neighbor v.X s) (nm : n ≤ 2*m) (mn : m ≤ 2*n)
    (room : Room m s a) (hw : 0 ≤ w) (hw' : w ≤ 1) (avg : avgDefect v.X ⌊a*m⌋₊ ≤ w)
    (gap : density (v.Y 1)-density (v.Y 0) ≤ (C+2)/n)
    (mid : ξ ≤ density (v.Y 0) ∧ density (v.Y 0) ≤ 1-ξ) :
    ∃ r : Initial.History m, r.toFinset=univ ∧
      Swap.backward m s (mark r (v.Y 0)) (mark r (v.Y 1)) ≤ 2*edgeCap a C/n ∧
      ∃ i, p.constants.influence*m*m.choose s ≤ 3*∑ v', Swap.changeCount s (mark r (v.Y 0)) i v' := by
  obtain ⟨lo,hi,_,r,_,hr,b,q,y,_⟩ := commonLex15 law (base v f) room hw avg
  have pm := room.numbers.1
  have pn : 0 < (n:ℝ) := by
    have : (m:ℝ) ≤ 2*n := by exact_mod_cast mn
    linarith
  obtain ⟨hx,hx',ha,_,hc⟩ := p.args
  obtain ⟨e,d⟩ := edgeCosts ha hc pm pn mn nm hw' gap b q y
  refine ⟨r,hr,d,?_⟩
  have h := (window room).band 0 (by decide)
  have l : 1/3 ≤ (s:ℝ)/m := (le_div_iff₀ pm).mpr (by push_cast at h;linarith)
  have t : (s:ℝ)/m ≤ 2/3 := (div_le_iff₀ pm).mpr (by push_cast at h;linarith)
  have w := jlaw p.constants.k ξ p.constants.K hx hx' p.trunc.1 p.trunc.2
    m (by have := p.johnson.2.2.1;omega) s lo hi l t (mark r (v.Y 0)) (binary r (v.Y 0))
  rw [densityRate r hr] at w
  obtain ⟨i,j,z,c⟩ := w mid.1 mid.2 (e.trans (div_le_div_of_nonneg_right hp.1 pm.le))
  rw [p.johnson.1] at c
  exact Swap.starLower _ hi.le z c

