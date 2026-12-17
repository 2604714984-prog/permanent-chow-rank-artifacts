module

public import PermExit1P2.FourLift

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Four
open _root_.Perm86.P2.Lex
universe u
variable {K : Type u} [Field K] [CharZero K] {n m s : ℕ} {I : P2BridgeInterface K m}
    {v : CommonNode I s 3} {i : Fin m} {a ε w ξ C : ℝ} {src : P2NumericInterface}

def edgeCap (a C : ℝ) := 2*(6528/a)*(2*(C+2)+224/a^2)+2*(C+2)
def mixCap (a C : ℝ) := 1040*(C+10)+8*edgeCap a C

def priced (p : FourScale src n a ξ C) : Prop :=
  edgeCap a C ≤ p.constants.K ∧ mixCap a C ≤ p.constants.mix

theorem edgePositive (ha : 0 < a) (hc : 0 < C) : 0 < edgeCap a C := by
  unfold edgeCap;positivity

theorem pricedUniform (hj : JohnsonNumbers src)
    (hx : 0 < ξ) (hx' : ξ ≤ 1/2) (ha : 0 < a) (ha' : a < 1/100) (hc : 0 < C) :
    ∃ c : FourConstants, ∃ N : ℕ, ∀ n ≥ N, ∃ p : FourScale src n a ξ C,
      p.constants=c ∧ priced p := by
  have k := edgePositive ha hc
  have y : 1 ≤ mixCap a C := by unfold mixCap;linarith
  obtain ⟨c,e,f,N,h⟩ := fourUniform hj hx hx' ha ha' hc _ _ k y
  refine ⟨c,N,fun n hn => ?_⟩
  obtain ⟨p,hp⟩ := h n hn
  exact ⟨p,hp,by rw [priced,hp,e,f];exact ⟨le_rfl,le_rfl⟩⟩

theorem edgeCosts {F G b y z : ℝ} (ha : 0<a) (hc : 0<C) (pm : 0 < (m:ℝ)) (pn : 0 < (n:ℝ))
    (mn : m ≤ 2*n) (nm : n ≤ 2*m) (hw : w ≤ 1) (gap : z-y ≤ (C+2)/n)
    (forward : F ≤ 6528/a*(z-y+224/(a^2*m)*w))
    (back : G=F+z-y) (swap : b ≤ F+G) :
    b ≤ edgeCap a C/m ∧ G ≤ 2*edgeCap a C/n := by
  have u : z-y ≤ 2*(C+2)/m := gap.trans ((div_le_div_iff₀ pn pm).mpr (by
    have k : (m:ℝ) ≤ 2*n := by exact_mod_cast mn
    linarith only [mul_le_mul_of_nonneg_left k (by positivity : 0≤C+2)]))
  have d := mul_le_mul_of_nonneg_left hw (by positivity : 0≤224/(a^2*m))
  have f := forward.trans (mul_le_mul_of_nonneg_left (add_le_add u d) (by positivity))
  rw [mul_one,← div_div] at f
  have pos : 0 ≤ 6528/a*(2*(C+2)/m+224/a^2/m) := by positivity
  have eq : edgeCap a C/m = 2*(6528/a*(2*(C+2)/m+224/a^2/m))+2*(C+2)/m := by
    unfold edgeCap;ring
  constructor
  · rw [eq];linarith
  apply le_trans (b:=edgeCap a C/m)
  · rw [eq];linarith
  apply (div_le_div_iff₀ pm pn).mpr
  have k : (n:ℝ) ≤ 2*m := by exact_mod_cast nm
  linarith only [mul_le_mul_of_nonneg_left k (edgePositive ha hc).le]

theorem priceBound (p : FourScale src n a ξ C) (hp : priced p)
    (pn : 0 < (n:ℝ)) {d e : ℝ} (he : e ≤ (C+10)/n) :
    4*(4*(5*max d 0+65*e))+4*(2*edgeCap a C/n)+2*max d 0 ≤
      p.constants.mix*(max d 0+1/n) := by
  have h := p.args.2.2.2.2
  have l := edgePositive p.args.2.2.1 h
  have k : 82 ≤ mixCap a C := by unfold mixCap;linarith
  have b := mul_le_mul_of_nonneg_right (k.trans hp.2) (le_max_right d 0)
  have q := mul_le_mul_of_nonneg_right hp.2 (by positivity : 0 ≤ 1/(n:ℝ))
  unfold mixCap at q
  simp only [div_eq_mul_inv] at q he ⊢
  linarith only [b,q,he]

