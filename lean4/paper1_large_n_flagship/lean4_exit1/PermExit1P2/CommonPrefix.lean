module

public import PermExit1P2.PrefixFour

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s b t : ℕ} {c : ℝ}

namespace Initial

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
    {Y : Space K n A.s} {v : Cursor K n A.s} {R : Flags n} {r : History n}

def Law (A : LocalInput I L n2) (Y : Space K n A.s) (b : ℕ) (c : ℝ) : Prop :=
  let P := pot A Y b c 0
  P = (start A Y).gap b + (2*b+5)*32/c^2*w₀ L c/n ∧ 0 ≤ P ∧
    (∀ k : ℕ, (k:ℝ) < 2*power n 19 20 → mean A Y k (absGap b) ≤ 2*P) ∧
    (∑ k ∈ Finset.range (horizon n), pay A Y k ≤ 2*n*P/b) ∧
    ∃ t : ℕ, power n 19 20 ≤ t ∧ (t:ℝ) < 2*power n 19 20 ∧
    ∃ perm : History n, perm.Nodup ∧ perm.toFinset = univ ∧
      let u := (perm.take t).reverse
      u ∈ orders n t ∧ FourCaps A Y b c t u

def applies (p : PrefixScale n b c) : Prop :=
  22*b ≤ p.drift ∧ prefixRoom n b c ∧
  ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n) (I : P2BridgeInterface K n)
    (n2 : 2 ≤ n) (A : LocalInput I L n2), P2SliceInterface A →
    ∀ Y : Space K n A.s, Law A Y b c

end Initial

open Initial
variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
    {src : P2NumericInterface}

/-- 所有输入子空间共用尺度。每个子空间选一条排列，同时控制四项。 -/
theorem commonPrefix (A : LocalInput I L n2) (laws : P2SliceInterface A)
    (Y : Space K n A.s) (p : PrefixScale n b c) (w : prefixRoom n b c)
    (hd : 22*b ≤ p.drift) : Initial.Law A Y b c := by
  obtain ⟨a,d⟩ := estimates p w laws Y hd
  obtain ⟨t,ht,r,hr,h⟩ := fourAtOnce p w laws Y hd
  obtain ⟨perm,u,v,f⟩ := extendOrder hr
  obtain ⟨l,m⟩ := mem_Ico.mp ht
  refine ⟨?_,firstPos p laws Y,fun i hi => ?_,d,t,Nat.ceil_le.mp l,Nat.lt_ceil.mp m,
    perm,u,v,?_⟩
  · simp only [pot,mean,orders,avg,answers,sum_singleton,card_singleton,Nat.cast_one,
      div_one,LinearMap.proj_apply,gap,shift,costUnit]
    ring
  · have g := a i (Nat.lt_ceil.mpr hi).le
    exact g.2.1.trans g.2.2
  · simp only [f,List.reverse_reverse]
    exact ⟨hr,h⟩

theorem prefixApply (hb : 3 ≤ b) (hc : c=1/32 ∨ c=sam) (x y : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p : PrefixScale n b c, p.drift = driftStar b x y ∧ Initial.applies.{u} p := by
  obtain ⟨N,g⟩ := prefixUniform hb hc x y
  have h : 0 < c := by rcases hc with d|d <;> linarith [samHalfRange.1]
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop N,prefixEventually b h] with n hn w
  obtain ⟨p,hp⟩ := g n hn
  have a := (driftStar_bounds b x y).1.trans_eq hp.symm
  exact ⟨p,hp,a,w,fun _ _ _ _ _ _ A laws Y => commonPrefix A laws Y p w a⟩

theorem samePrefix (hc : c=1/32 ∨ c=sam) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H : ∀ d, oddDegree d → HighScale src n b c d,
      commonDrift H → ∀ d hd, Initial.applies.{u} (H d hd).prefix := by
  have h : 0 < c := by rcases hc with e|e <;> linarith [samHalfRange.1]
  apply Filter.eventually_atTop.mp
  filter_upwards [prefixEventually b h] with n w H g d hd
  obtain ⟨x,y,z⟩ := g
  have a := (driftStar_bounds b x y).1.trans_eq (z d hd).symm
  exact ⟨a,w,fun _ _ _ _ _ _ A laws Y => commonPrefix A laws Y (H d hd).prefix w a⟩

