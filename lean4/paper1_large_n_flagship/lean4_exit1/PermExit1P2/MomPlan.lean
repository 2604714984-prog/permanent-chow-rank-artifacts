module

public import PermExit1P2.MomTail
public import PermExit1P2.MomOrder
public import PermExit1P2.MomWindow

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}
open Filter
open scoped Topology

variable {b : ℕ} {c C a : ℝ}

theorem traceBound (src : P2NumericInterface) (b : ℕ) (w : ℕ → HighConstants)
    (l E : ℝ) : ∃ err : ℝ, 0 < err ∧ E ≤ err ∧ ∀ᶠ n : ℕ in atTop,
      ∀ d, oddDegree d → (highTrace src b d (w d) l).2 ≤ n ∧
        (highTrace src b d (w d) l).1 ≤ err := by
  let j := highTrace src b 3 (w 3) l
  let k := highTrace src b 5 (w 5) l
  refine ⟨max (max 1 E) (max j.1 k.1),lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    ((le_max_left _ _).trans (le_max_left _ _)),(le_max_right _ _).trans (le_max_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop j.2,eventually_ge_atTop k.2] with n u v d h
  rcases h with rfl|rfl
  · exact ⟨u,(le_max_left _ _).trans (le_max_right _ _)⟩
  exact ⟨v,(le_max_right _ _).trans (le_max_right _ _)⟩

def highValues {n b : ℕ} {c : ℝ}
    (f : ∀ d, oddDegree d → HighScale src n b c d) (w : ℕ → HighConstants)
    (x y : ℝ) : Prop :=
  ∀ d hd, (f d hd).constants = w d ∧ (f d hd).prefix.drift = driftStar b x y

theorem highValues.same {n m : ℕ} {w : ℕ → HighConstants} {x y : ℝ}
    {f : ∀ d, oddDegree d → HighScale src n b c d} {g : ∀ d, oddDegree d → HighScale src m b c d}
    (h : highValues f w x y) (u : highValues g w x y) : sameHigh f g :=
  fun d hd => ⟨(h d hd).1.trans (u d hd).1.symm,(h d hd).2.trans (u d hd).2.symm⟩

set_option maxHeartbeats 700000 in
theorem momentUniform (src : P2NumericInterface) (hb : 3 ≤ b) (hC : 0 < C)
    (ha : 0 < a) (hu : a ≤ 1) (x y E : ℝ) :
    ∃ w, ∃ v : MomentCaps, E ≤ v.err ∧ ∀ᶠ n : ℕ in atTop, ∃ m : MomentScale src n b,
      m.caps = v ∧ m.tiny.constants = tinyConstants a ∧ highValues m.high w x y ∧
      m.badRatio = badTerm (tinyConstants a).logCap n := by
  obtain ⟨w,r⟩ := highPair src hb (Or.inr rfl) hC x y
  let A := (tinyConstants a).logCap
  have p : 0 < A := by unfold A tinyConstants;dsimp;positivity
  let l := 4+2*A
  obtain ⟨err,u,g,t⟩ := traceBound src b w l E
  let v : MomentCaps := ⟨16,l,2*(err+2),2*(err+2)+2*b+4,err,1/2⟩
  have h := ((badLimit A).add momentLimit).const_mul err
  rw [add_zero,mul_zero] at h
  refine ⟨w,v,g,?_⟩
  filter_upwards [r,t,tinyUniform ha hu,orderReady A,
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n i j k o q
  choose f hf using i
  obtain ⟨a₁,h₁⟩ := k
  have e : v.badRatio a₁ = badTerm A n := by rw [MomentCaps.badRatio,h₁];rfl
  have same : commonDrift f := ⟨x,y,fun d hd => (hf d hd).2.1⟩
  refine ⟨⟨f,same,a₁,v,⟨by norm_num [v],show 0 < l by unfold l;positivity,
    show 0 < 2*(err+2) by positivity,u,by norm_num [v],le_rfl⟩,?_,?_,?_,
    by norm_num [v],by norm_num,⟨?_,le_rfl⟩,?_⟩,rfl,h₁,
    fun d hd => ⟨(hf d hd).1,(hf d hd).2.1⟩,e⟩
  · intro d hd
    unfold HighScale.trace
    rw [(hf d hd).1]
    exact j d hd
  · intro d hd
    dsimp only
    rw [(hf d hd).1]
    exact (hf d hd).2.2
  · rw [h₁]
    exact o
  · rw [e]
    change err*(badTerm A n+momentError n) < 1/2 at q
    unfold momentError at q
    simp only [← add_assoc] at q
    exact q.le
  · have hp := a₁.logCap.1
    change 0 < (2*(err+2)+2)/a₁.constants.lex
    positivity

