module

public import PermExit1P2.LexLaw

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s : ℕ}

namespace Lex
open Initial
variable {Y : Space K n s} {R P S : Flags n} {r : History n} {i : Fin n}

variable {a : ℝ} {X : Space K n 1} {Z : Space K n (s+1)} {v : Cursor K n s} {d : ℕ}


variable {μ : Law K n s}

theorem On.drift (h : On X R μ) (m : matchesRank L X) (law : Neighbor X s)
    (p : Room n s a) (ht : R.card+(d+1) ≤ depth n a) :
    avg Rᶜ (fun i => potential L a d (insert i R) (update μ i)) ≤
      potential L a (d+1) R μ+(22/n)*potential L a (d+1) R μ-(1/(n:ℝ))*bill μ := by
  have w := h.mono (f:=fun v => avg Rᶜ (fun i => branch i (gap 1) v))
    (g:=fun v => gap 1 v+(22/n)*(gap 1 v+7*reserve L a (d+1) R)-(1/(n:ℝ))*siteMean stake v)
    (fun _ hv => hv.meanDrift m law p ht (by omega))
  rw [expectSub,expectAdd,expectScale,expectAdd,h.const,expectScale] at w
  unfold potential bill
  rw [avgAdd,avgScale,reserveAvg L p ht]
  have e : avg Rᶜ (fun i => update μ i (gap 1)) =
      μ (fun v => avg Rᶜ (fun i => branch i (gap 1) v)) :=
    expectAvg μ Rᶜ (fun v i => branch i (gap 1) v)
  rw [e]
  linarith only [w]

theorem On.choose (h : On X R μ) (m : matchesRank L X) (law : Neighbor X s)
    (p : Room n s a) (ht : R.card+(d+1) ≤ depth n a) {z : ℝ} (hz : 0 ≤ z)
    (k : potential L a (d+1) R μ ≤ ((d:ℝ)+1)*z) (b : 2*n*z < bill μ) :
    ∃ i ∉ R, potential L a d (insert i R) (update μ i) < d*z := by
  let F := fun i => potential L a d (insert i R) (update μ i)
  have j := (reserveBound p ht).1
  obtain ⟨i,hi,y⟩ := exists_min_image Rᶜ F j
  have u := avgMono Rᶜ (f:=fun _ => F i) (g:=F) y
  rw [avgConst j] at u
  refine ⟨i,mem_compl.mp hi,lt_of_le_of_lt (u.trans (h.drift m law p ht)) ?_⟩
  have pt := p.numbers.1
  have dd : (d:ℝ)+1 ≤ depth n a := by exact_mod_cast (show d+1≤depth n a by omega)
  have r : 22/n*potential L a (d+1) R μ ≤ z := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pt]
    linarith only [k,mul_le_mul_of_nonneg_right
      (show 22*((d:ℝ)+1) ≤ n by linarith only [dd,p.numbers.2.1]) hz]
  have f : 2*z < (1/(n:ℝ))*bill μ := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ pt];linarith
  linarith only [k,r,f]

