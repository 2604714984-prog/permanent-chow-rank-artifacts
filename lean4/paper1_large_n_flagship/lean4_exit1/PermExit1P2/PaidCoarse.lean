module

public import PermExit1P2.HighDegree

@[expose] public section
noncomputable section
namespace Perm86.P2.Link
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Tall Initial Filter
open scoped Topology

variable {C : ℝ}

theorem highPaid (src : P2NumericInterface) (hb : 3 ≤ b) (hc : c=1/32 ∨ c=sam)
    (hC : 0 < C) (x y : ℝ) :
    ∃ w : ℕ → HighConstants, (∀ d, (w d).CH = C) ∧ ∀ᶠ n : ℕ in atTop,
      ∀ d, ∀ _hd : oddDegree d, ∃ H : HighScale src n b c d,
        H.constants = w d ∧ H.prefix.drift = driftStar b x y ∧ fitsWindow n b d (w d) := by
  obtain ⟨i,hi,a⟩ := highUniform src hb hc (Or.inl rfl : oddDegree 3) hC x y
  obtain ⟨j,hj,f⟩ := highUniform src hb hc (Or.inr rfl : oddDegree 5) hC x y
  refine ⟨fun d => if d=3 then i else j,fun d => by dsimp;split <;> assumption,?_⟩
  filter_upwards [a,f,windowReady b 3 i,windowReady b 5 j] with n u v p q d hd
  obtain ⟨r,g,h⟩ := u
  obtain ⟨s,k,l⟩ := v
  rcases hd with rfl|rfl
  · exact ⟨r,g,h,p⟩
  exact ⟨s,k,l,q⟩

theorem coarsePaid (src : P2NumericInterface) (x y E : ℝ) :
    ∃ w, ∃ v : CoarseCaps, E ≤ v.big ∧ ∀ᶠ n : ℕ in atTop, ∃ m : CoarseScale src n,
      m.caps = v ∧ highValues m.high w x y ∧
      ∀ d hd, usable (m.high d hd) ∧ fitsWindow n 3 d (m.high d hd).constants ∧ m.caps.win=16 := by
  obtain ⟨w,s,r⟩ := highPaid src (b:=3) le_rfl (Or.inl rfl) (by norm_num : (0:ℝ)<215040) x y
  obtain ⟨err,u,g,t⟩ := traceBound src 3 w 4 (E/4)
  let v : CoarseCaps := ⟨16,4,4*err⟩
  have h := coarseLimit.const_mul (4*err)
  rw [mul_zero] at h
  refine ⟨w,v,show E ≤ 4*err by linarith,?_⟩
  filter_upwards [prefixEventually 3 (by norm_num : (0:ℝ)<1/32),r,t,coarseReady,coarseTail,
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n a i j k o q
  choose f hf using i
  refine ⟨⟨k.1,f,⟨x,y,fun d hd => (hf d hd).2.1⟩,v,⟨by norm_num [v],by norm_num [v],
    show 0 < 4*err by positivity,k.2,?_⟩,q.le,o⟩,rfl,(fun d hd => ⟨(hf d hd).1,(hf d hd).2.1⟩),?_⟩
  swap
  · intro d hd
    exact ⟨⟨a,(driftStar_bounds 3 x y).1.trans_eq (hf d hd).2.1.symm,
      fun _ => by rw [(hf d hd).1,s]⟩,by rw [(hf d hd).1];exact (hf d hd).2.2,rfl⟩
  intro d hd
  unfold HighScale.trace
  rw [(hf d hd).1]
  exact ⟨(j d hd).1,mul_le_mul_of_nonneg_left (j d hd).2 (by norm_num)⟩

