module
public import PermExit1P1.CutMatrix
public import PermExit1P1.ParityPair

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D u v : ℕ} {p : ℝ}

def letters (t : Letter) (e : Signs N) (I : Board N) := ∏ i ∈ I, recover t (e i)

def wordValue (I J R : Board N) (e : Signs N) :=
  letters (true,true) e R * letters (true,false) e I * letters (false,true) e J

def wordSum (M : Slice N v → LayerOp N u) (e : Signs N) :=
  ∑ R, ∑ I, ∑ J, M R I J * wordValue I.val J.val R.val e

def colorMatrix (Q : LayerOp N D) (C : Board N) (a : Bits N) (u v : ℕ)
    (R : Slice N v) : LayerOp N u :=
  if Disjoint C R.val then cutQ Q (C ∪ R.val) a u else 0

def blockMatrix (Q : LayerOp N D) (C : Board N) (u v : ℕ)
    (R : Slice N v) : LayerOp N u :=
  if Disjoint C R.val then crossQ Q (C ∪ R.val) u else 0

def typeForm (Q : LayerOp N D) (u v : ℕ) (e : Signs N) :=
  ∑ C : Slice N (D-(u+v)), wordSum (blockMatrix Q C.val u v) e

def randomize (a : Bits N) (z : Bits N × Bits N) : Equiv.Perm (Signs N) :=
  Function.Involutive.toPerm (fun e i =>
    (if a i && !(z.2 i) then !(e i).1 else (e i).1,
     if a i && !(z.2 i) then !(e i).2.1 else (e i).2.1,
     if z.1 i then (e i).2.2 else !(e i).2.2)) (by
    intro e; funext i; dsimp only; split_ifs <;> simp)

theorem randomLetters (a : Bits N) (e : Signs N) (z : Bits N × Bits N)
    (I J : Slice N u) (R : Slice N v) (h : occupies a true I.val ∧ occupies a false J.val) :
    letters (true,false) (randomize a z e) I.val =
      paritySign z.2 I * letters (true,false) e I.val ∧
    letters (false,true) (randomize a z e) J.val = letters (false,true) e J.val ∧
    letters (true,true) (randomize a z e) R.val =
      paritySign z.1 R * letters (true,true) e R.val := by
  have hs (b) : signR (!b) = -signR b := by cases b <;> simp [signR]
  simp only [letters,paritySign,← prod_mul_distrib]
  refine ⟨prod_congr rfl fun i hi => ?_,prod_congr rfl fun i hi => ?_,
    prod_congr rfl fun i _ => ?_⟩
  · cases hz : z.2 i <;> simp [randomize,recover,h.1 i hi,hz,hs,
      show signR false = -1 by rfl,show signR true = 1 by rfl]; ring
  · simp [randomize,recover,h.2 i hi]
  · cases hz : z.1 i <;> simp [randomize,recover,hz,hs,
      show signR false = -1 by rfl,show signR true = 1 by rfl]

theorem lettersNorm (t : Letter) (e : Signs N) (I : Slice N u) :
    ‖letters t e I.val‖ ≤ 4^u := by
  rw [letters,norm_prod]
  conv_rhs => rw [← I.property,← prod_const]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [(splitRecovery ..).1]
  refine (norm_sum_le ..).trans (le_trans (sum_le_sum fun b _ => ?_)
    (splitRecovery t (e i)).2)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hs (b) : |signR b| = 1 := by cases b <;> simp [signR]
  rcases t with ⟨x,y⟩
  cases x <;> cases y <;> cases b <;> simp [recoveryBit,hs]

theorem colorBound (hp : 2 ≤ p) (Q : LayerOp N D) (hq : contractive Q)
    (C : Board N) (a : Bits N) :
    LBound p (pairScale u v p N) (wordSum (colorMatrix Q C a u v)) := by
  let M := colorMatrix Q C a u v
  have hm (R) : contractive (M R) := by
    unfold M colorMatrix
    split
    · exact cutContract Q hq _ _
    rw [opContract,norm_zero]; norm_num
  refine LBound.permute _ (randomize a) (by unfold pairScale chaosScale; positivity) fun e => ?_
  have h := parityPair hp M hm (fun R => letters (true,true) e R.val)
    (fun I => letters (true,false) e I.val) (fun J => letters (false,true) e J.val)
    (lettersNorm _ _) (lettersNorm _ _) (lettersNorm _ _)
  convert h using 1
  funext z
  unfold wordSum
  refine sum_congr rfl fun R _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun I _ => ?_
  simp only [mulVec,dotProduct,Finset.mul_sum]
  refine sum_congr rfl fun J _ => ?_
  by_cases ht : occupies a true I.val ∧ occupies a false J.val
  · obtain ⟨h1,h2,hr⟩ := randomLetters a e z I J R ht
    rw [wordValue,h1,h2,hr]
    unfold M
    ring
  have he : colorMatrix Q C a u v R I J = 0 := by
    unfold colorMatrix; split <;> simp [cutQ,ht]
  simp [M,he]

end Perm86.P1
