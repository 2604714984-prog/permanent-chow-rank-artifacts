module

public import PermExit1P2.OpenForce

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter

def openingPrice (e : EndPlan src) :=
  8*max (2*e.base.caps.K+10) e.base.caps.read/e.span.ζ

theorem openingUniform (e : EndPlan src) (hj : JohnsonNumbers src)
    (K M : ℝ) (hk : 0 < K) (hm : 1 ≤ M) :
    ∃ a : OpeningData, ∃ c : FourConstants, c.K = K ∧ c.mix = M ∧ a.C = openingPrice e ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ f : OpeningScale n e, f.data = a ∧ f.gap.constants = c := by
  let b := max (2*e.base.caps.K+10) e.base.caps.read
  let x := e.span.ζ/8
  let C := 8*b/e.span.ζ
  have hb : 0 < b := e.base.read.2.trans_le (le_max_right _ _)
  have hp := e.order.2.2.2.1
  have hz := e.order.2.2.2.2
  have hx : 0 < x := by unfold x; positivity
  have hu : x ≤ 1/2 := by unfold x; linarith
  have hc : 0 < C := by unfold C; positivity
  have hr : b/C < e.span.ζ/4 := by
    unfold C
    field_simp
    linarith
  obtain ⟨c,u,v,N,f⟩ := fourUniform hj hx hu samHalfRange.1 samHalfRange.2 hc K M hk hm
  obtain ⟨f₀,h₀⟩ := f N le_rfl
  have hg : 0 < c.gap := h₀ ▸ f₀.transfer.2.2.1
  obtain ⟨T,t⟩ := exists_nat_gt (4*b/(c.gap*e.span.ζ))
  have ht : 0 < (T:ℝ) := lt_trans (by positivity) t
  have hT : 1 ≤ T := by exact_mod_cast ht
  have hs : b/(T*c.gap) < e.span.ζ/4 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [(div_lt_iff₀ (by positivity : 0 < c.gap*e.span.ζ)).mp t]
  let a : OpeningData := ⟨T,x,C,b⟩
  refine ⟨a,c,u,v,rfl,eventually_atTop.mp ?_⟩
  filter_upwards [openingReady T,eventually_ge_atTop N] with n ready hn
  obtain ⟨w,hw⟩ := f n hn
  have gw : b/(T*w.constants.gap) < e.span.ζ/4 := by rw [hw]; exact hs
  refine ⟨⟨a,le_rfl,w,⟨hT,ready.1,hx,?_,hr,gw⟩,?_,ready.2.2⟩,rfl,hw⟩
  · change e.span.ζ/8 < _
    linarith
  · intro h hh
    exact ⟨openChoose (hh.trans ready.1),ready.2.1 h hh⟩

