module

public import PermExit1P2.LexCap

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


end Lex

open _root_.Perm86.P2.Lex

/-- 两层的共同全排列，三个概率均使用完整层的分母。 -/
theorem commonLex15 {X : Space K n 1} {Y : Space K n s} {Z : Space K n (s+1)}
    (neighbor : Neighbor X s) (inc : ∀ x ∈ X, ∀ y ∈ Y, product x y ∈ Z)
    {a : ℝ} (p : Room n s a) {w : ℝ} (hw : 0 ≤ w) (avg : avgDefect X ⌊a*n⌋₊ ≤ w) :
    let C := 6528/a
    let W := 224/(a^2*n)*w
    let y := density Y
    let z := density Z
    0 < s ∧ s < n ∧ 0 ≤ W ∧
    ∃ r : Initial.History n, r.Nodup ∧ r.toFinset=univ ∧
      let f := mark r Y
      let g := mark r Z
      let F := Swap.forward n s f g
      let G := Swap.backward n s f g
      let β := Swap.beta n s f
      F ≤ C*(z-y+W) ∧ G=F+z-y ∧ β ≤ F+G ∧
      y*log (1/y) ≤ 2*n*β ∧
      y*log (1/y)/(2*n*(2*C+1)) - (2*C/(2*C+1))*W ≤ z-y := by
  have act : acts X ∅ Y Z := fun x hx _ => inc x hx
  obtain ⟨r,hr,e,b⟩ := cap neighbor p act avg
  have hs := p.numbers.2.2.2.2.2.2.2.1
  have h : 0 < s := by
    simpa [Cursor.occupation,start] using ((rootValid act).room p (by simp)).2.1
  have q := Swap.balance hs (mark r Y) (mark r Z)
  have f := Swap.swapExit (mark r Y) (mark r Z) s
  have g := Swap.layerEntropy hs.le (mark r Y) (binary r Y)
  rw [densityRate r e,densityRate r e] at q
  rw [densityRate r e] at g
  have a₀ := p.rate
  exact ⟨h,hs,by positivity,r,hr,e,b,q,f,g,entropyToGrowth p.numbers.1 b q f g (by positivity)⟩

