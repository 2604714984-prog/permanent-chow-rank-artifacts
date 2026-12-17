module

public import PermExit1P2.LexRoom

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

def reserve (L : Parent K n) (a : ℝ) (d : ℕ) (R : Flags n) :=
  costUnit n a*totalMean L R (batch n a+d)

theorem reservePos (L : Parent K n) (a : ℝ) (d : ℕ) (R : Flags n) :
    0 ≤ reserve L a d R := mul_nonneg (by unfold costUnit;positivity) (totalPos _ _ _)

theorem reserveBound (p : Room n s a) (ht : R.card+d ≤ depth n a) :
    Rᶜ.Nonempty ∧ batch n a+d ≤ Rᶜ.card ∧ 0 < batch n a+d := by
  obtain ⟨_,_,_,_,u,v,w,_⟩ := p.numbers
  rw [← card_pos,card_compl,Fintype.card_fin]
  omega

theorem reservePin (L : Parent K n) (p : Room n s a) (ht : R.card+d ≤ depth n a)
    {q : ℕ} (hq : 0 < q) (hq' : q+1 ≤ batch n a) :
    defectMean L R q/q ≤ reserve L a d R ∧
    (∀ i ∉ R,defectMean L (insert i R) q/q ≤ reserve L a d R) ∧
    (zeroSites L R).card/(Rᶜ.card:ℝ) ≤ reserve L a d R := by
  let m := Rᶜ.card
  let M := batch n a+d
  let u := totalMean L R M
  have hm : m+R.card=n := by
    unfold m;rw [card_compl,Fintype.card_fin]
    exact Nat.sub_add_cancel (by simpa using card_le_univ R)
  obtain ⟨_,t,o⟩ := reserveBound p ht
  have pm : (0:ℝ) < m := by exact_mod_cast o.trans_le t
  have pM : (0:ℝ) < M := by exact_mod_cast o
  have u₀ := totalPos L R M
  have hp := p.rate
  have pn := p.numbers.1
  have v : a*n/4 ≤ (M:ℝ)-1 := by
    unfold M;push_cast;linarith [p.numbers.2.2.2.1,Nat.cast_nonneg (α:=ℝ) d]
  have e := mul_le_mul_of_nonneg_right p.small.le (by positivity : 0 ≤ a*n)
  have f : u/M ≤ reserve L a d R := by
    have g : 1/(M:ℝ) ≤ costUnit n a := (div_le_div_iff₀ pM (by positivity : 0<a^2*n)).mpr
      (by linarith [show 0 ≤ a*n by positivity])
    simpa only [reserve,u,M,one_div,div_eq_inv_mul,mul_one] using mul_le_mul_of_nonneg_right g u₀
  have j : (m:ℝ)/(M*((M:ℝ)-1)) ≤ costUnit n a := by
    have l : 0 < (M:ℝ)-1 := lt_of_lt_of_le (by positivity) v
    apply (div_le_div_iff₀ (mul_pos pM l) (by positivity : 0<a^2*n)).mpr
    have g := mul_le_mul (show a*n/4 ≤ (M:ℝ) by linarith) v (by positivity) pM.le
    have r := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ n by exact_mod_cast (show m≤n by omega))
      (by positivity : 0 ≤ a^2*n)
    linarith only [g,r,sq_nonneg (a*n)]
  obtain ⟨_,_,z,g,k⟩ := repin L R m M q hm hq (by unfold M;omega) t
  refine ⟨z.trans f,fun i hi => (g i hi).trans ?_,le_trans ?_ f⟩
  · rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right j u₀
  exact (div_le_div_iff₀ pm pM).mpr (by rw [mul_comm u];exact k)

theorem reserveAvg (L : Parent K n) (p : Room n s a) (ht : R.card+(d+1) ≤ depth n a) :
    avg Rᶜ (fun i => reserve L a d (insert i R)) = reserve L a (d+1) R := by
  have h := (reserveBound p ht).2.1
  have g := averagePins Rᶜ (fun T => nullity L (R ∪ T)) (batch n a+d) (by omega)
  have b := card_pos.mpr (reserveBound p ht).1
  unfold reserve
  rw [avgScale,avg]
  congr 1
  rw [div_eq_iff (by positivity : (Rᶜ.card:ℝ) ≠ 0),mul_comm,← Nat.add_assoc]
  apply Eq.trans _ g
  refine sum_congr rfl fun i _ => ?_
  have e : (insert i R)ᶜ = Rᶜ.erase i := by ext;simp
  simp only [totalMean,e,insert_union,union_insert]

