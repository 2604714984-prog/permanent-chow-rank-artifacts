module

public import PermExit1P1.Tail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Finset Real
noncomputable section
namespace Perm86.P1.Hypergeom

structure Draw where
  population : ℕ
  marked : ℕ
  length : ℕ
  pos : 0 < population
  marks : marked ≤ population
  size : length ≤ population

def Draw.bad (d : Draw) (x : ℝ) (i : ℕ) : ℝ :=
  if x ≤ |(i:ℝ) - d.length*((d.marked:ℝ)/d.population)| then 1 else 0

theorem Draw.cap (d : Draw) {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : d.length ≤ M) :
    meanHG d.population d.marked d.length (d.bad x) ≤ 2*exp (-2*x^2/M) := by
  change deviation _ _ _ _ ≤ _
  rcases d.length.eq_zero_or_pos with he|hp
  · rw [he, zeroTail _ _ hx]
    positivity
  refine (hypergeomTail_strong d.pos d.marks d.size hx).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  have h1 : (0:ℝ) < d.length := by exact_mod_cast hp
  have h2 : (d.length:ℝ) ≤ M := by exact_mod_cast hM
  rw [div_le_div_iff₀ h1 (h1.trans_le h2)]
  exact mul_le_mul_of_nonpos_left h2 (by nlinarith [sq_nonneg x])

theorem stoppedUnion {Ω L : Type} [Fintype Ω] [Fintype L] [DecidableEq L]
    {n T H N h : ℕ} (hn : 0 < n) (hN : 0 < N) (hh : h ≤ N) (hT : T ≤ N)
    (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a)
    (readCount : ℕ → Ω → ℕ) (stop : Ω → ℕ) (hstop : ∀ a, stop a ≤ T)
    (fixed : ∀ k ≤ T, ∀ f : ℕ → ℝ,
      ∑ a, w a * f (readCount k a) = meanHG N h k f)
    (leaf : Ω → L) (draw : L → Draw) (hdraw : ∀ l, (draw l).length ≤ H)
    (last : Ω → ℕ)
    (conditional : ∀ l, ∀ f : ℕ → ℝ,
      ∑ a ∈ univ.filter (fun a => leaf a = l), w a * f (last a) =
        (∑ a ∈ univ.filter (fun a => leaf a = l), w a) *
          meanHG (draw l).population (draw l).marked (draw l).length f) :
    let x := (n:ℝ)^(2/3:ℝ)
    (∑ a, w a * max
      (if x ≤ |(readCount (stop a) a:ℝ) - (stop a:ℝ)*((h:ℝ)/N)| then 1 else 0)
      ((draw (leaf a)).bad x (last a))) ≤
        2*((T:ℝ)+1)*exp (-2*(n:ℝ)^(4/3:ℝ)/(max T H:ℕ)) := by
  classical
  intro x
  have hx : 0 < x := by unfold x; positivity
  have hnorm : ∑ a, w a = 1 := by
    simpa [meanHG, mass] using fixed 0 (Nat.zero_le _) (fun _ => 1)
  let C := 2*exp (-2*x^2/(max T H:ℕ))
  let B (k i : ℕ) : ℝ := if x ≤ |(i:ℝ) - k*((h:ℝ)/N)| then 1 else 0
  have Bpos (k i : ℕ) : 0 ≤ B k i := by unfold B; split <;> norm_num
  let F (a : Ω) := (draw (leaf a)).bad x (last a)
  have hF (a : Ω) : 0 ≤ F a := by unfold F Draw.bad; split <;> norm_num
  have lastBound : ∑ a, w a * F a ≤ C := by
    rw [← sum_fiberwise univ leaf, ← one_mul C, ← hnorm, ← sum_fiberwise univ leaf, sum_mul]
    refine sum_le_sum fun l _ => ?_
    have eq : ∑ a ∈ univ.filter (fun a => leaf a = l), w a * F a =
        ∑ a ∈ univ.filter (fun a => leaf a = l), w a * (draw l).bad x (last a) := by
      refine sum_congr rfl fun a ha => ?_
      simp [F, (mem_filter.mp ha).2]
    rw [eq, conditional l ((draw l).bad x)]
    exact mul_le_mul_of_nonneg_left ((draw l).cap hx ((hdraw l).trans (le_max_right T H)))
      (sum_nonneg fun a _ => hw a)
  have readBound : ∑ a, w a * (∑ k ∈ range (T+1), B k (readCount k a)) ≤ T*C := by
    simp only [mul_sum]
    rw [sum_comm, sum_range_succ', sum_congr rfl (fun k (hk : k ∈ range T) =>
      fixed (k+1) (mem_range.mp hk) (B (k+1)))]
    rw [fixed 0 (by omega), show meanHG N h 0 (B 0) = 0 from zeroTail N h hx, add_zero]
    calc
      _ ≤ ∑ _k ∈ range T, C := by
        refine sum_le_sum fun k hk => ?_
        have hk' : k+1 ≤ T := mem_range.mp hk
        exact (Draw.mk N h (k+1) hN hh (hk'.trans hT)).cap hx
          (hk'.trans (le_max_left T H))
      _ = _ := by simp
  refine le_trans ?_ ((add_le_add readBound lastBound).trans ?_)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw a)
    exact max_le (le_add_of_le_of_nonneg
      (single_le_sum (f := fun k => B k (readCount k a)) (fun k _ => Bpos ..)
        (mem_range_succ_iff.mpr (hstop a))) (hF a))
      (le_add_of_nonneg_left (sum_nonneg fun k _ => Bpos ..))
  · have eq : x^2 = (n:ℝ)^(4/3:ℝ) := by
      unfold x
      rw [sq, ← Real.rpow_add (by positivity)]
      norm_num
    unfold C
    rw [eq]
    exact le_of_eq (by ring)

end Perm86.P1.Hypergeom
