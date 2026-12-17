module

public import PermExit1P2.HighPlan

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}
open Filter
open scoped Topology

variable {b : ℕ} {c C : ℝ}

def fitsWindow (n b d : ℕ) (w : HighConstants) : Prop :=
  ∀ t h N, afterCut n t h N w.CH →
  ∀ s, window n s → ∀ z : ℕ, z ≤ t →
  |(z:ℝ)-t*(s:ℝ)/n| ≤ power n 3 4 → ∀ f : ℕ, f ≤ h →
  let j := (s:ℝ)-z+b-f
  0 ≤ j ∧ j+degreeD b d w.k ≤ N ∧ |j-N/2| ≤ 16*power n 3 4

theorem windowReady (b d : ℕ) (w : HighConstants) :
    ∀ᶠ n : ℕ in atTop, fitsWindow n b d w := by
  let D := degreeD b d w.k
  filter_upwards [eventually_ge_atTop 1,High.logRoom w.CH (b+10) (by norm_num : (0:ℝ)<3/4),
    High.shortCut w.CH D (by norm_num : (0:ℝ)<1/4),
    sublinearRoom (C:=128) (by norm_num : (0:ℝ)<3/4) (by norm_num) (by norm_num : (0:ℝ)<1)]
    with n u g h a t l N v s y z _ i f r
  change w.CH*log n+(b+10) ≤ power n 3 4 at g
  change 128*power n 3 4 ≤ 1*n at a
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have e : (N:ℝ)+t+l=n := by exact_mod_cast v.2.2
  have L := Nat.cast_nonneg (α:=ℝ) l
  have U := Nat.cast_nonneg (α:=ℝ) N
  have G := Nat.cast_nonneg (α:=ℝ) t
  have R := Nat.cast_nonneg (α:=ℝ) f
  have B := Nat.cast_nonneg (α:=ℝ) b
  have eq : (s:ℝ)-z+b-f-N/2 =
      (1-t/(n:ℝ))*(s-n/2:ℝ)-((z:ℝ)-t*(s:ℝ)/n)+b-f+l/2 := by
    field_simp
    linarith only [congrArg (fun x => x*(n:ℝ)) e]
  have k : |(1-t/(n:ℝ))*(s-n/2:ℝ)| ≤ 4*power n 3 4+10 := by
    rw [abs_mul,abs_of_nonneg (by linarith [(div_le_one pn).mpr (show (t:ℝ) ≤ n by linarith)] :
      0 ≤ 1-t/(n:ℝ))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (by positivity))).trans y
  have p : 0 ≤ power n 3 4 := by unfold power;positivity
  have m : |(s:ℝ)-z+b-f-N/2| ≤ 16*power n 3 4 := by
    rw [eq,abs_le]
    obtain ⟨x₁,x₂⟩ := abs_le.mp k
    obtain ⟨y₁,y₂⟩ := abs_le.mp i
    have q : (f:ℝ) ≤ l := by exact_mod_cast r
    have z := v.2.1
    constructor <;> linarith
  have D₀ := Nat.cast_nonneg (α:=ℝ) D
  have d := h t l N v
  obtain ⟨m₁,m₂⟩ := abs_le.mp m
  exact ⟨by linarith,show (s:ℝ)-z+b-f+D ≤ N by linarith,m⟩

def highTrace (src : P2NumericInterface) (b d : ℕ) (w : HighConstants) (l : ℝ) :=
  let D := degreeD b d w.k
  src.tracePair D (w.γ/D) 16 l

theorem highPair (src : P2NumericInterface) (hb : 3 ≤ b) (hc : c=1/32 ∨ c=sam)
    (hC : 0 < C) (x y : ℝ) :
    ∃ w : ℕ → HighConstants, ∀ᶠ n : ℕ in atTop,
      ∀ d, ∀ _hd : oddDegree d, ∃ H : HighScale src n b c d,
        H.constants = w d ∧ H.prefix.drift = driftStar b x y ∧ fitsWindow n b d (w d) := by
  obtain ⟨i,_,a⟩ := highUniform src hb hc (Or.inl rfl : oddDegree 3) hC x y
  obtain ⟨j,_,f⟩ := highUniform src hb hc (Or.inr rfl : oddDegree 5) hC x y
  refine ⟨fun d => if d=3 then i else j,?_⟩
  filter_upwards [a,f,windowReady b 3 i,windowReady b 5 j] with n u v p q d hd
  obtain ⟨r,g,h⟩ := u
  obtain ⟨s,k,l⟩ := v
  rcases hd with rfl|rfl
  · exact ⟨r,g,h,p⟩
  exact ⟨s,k,l,q⟩

