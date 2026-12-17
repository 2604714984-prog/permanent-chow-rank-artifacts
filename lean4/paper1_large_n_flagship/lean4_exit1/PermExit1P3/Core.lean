module

public import PermExit1P3.Position

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset
variable {n : ℕ} {U : P3UpstreamInterface} {b : Bands n}

def heightFloor (n : ℕ) : ℝ := 1-1/(n:ℝ)^12-2/(n:ℝ)^11

theorem heightHalf (hn : 3 ≤ n) : 1/2 ≤ heightFloor n := by
  have hp : (3:ℝ) ≤ n := by exact_mod_cast hn
  have a : 1/(n:ℝ)^12 ≤ 1/(3:ℝ)^12 := by gcongr
  have c : 2/(n:ℝ)^11 ≤ 2/(3:ℝ)^11 := by gcongr
  unfold heightFloor
  linarith

theorem smallImages (hn : 3 ≤ n) (x : Position b)
    (H : ℝ) (g : Fin b.count → ℝ)
    (sum : x.P = 1-H+∑ i, g i)
    (small : H ≤ 1/(n:ℝ)^12 ∧ ∀ i, -(1/(n:ℝ)^12) ≤ g i) : 1/2 ≤ x.P := by
  have hp : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h := sum_le_sum (s:=univ) (fun i _ => small.2 i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have a : (b.count:ℝ) ≤ n := by exact_mod_cast (arrowCount b (by omega)).2.1
  have c : b.count * (1/(n:ℝ)^12) ≤ 2/(n:ℝ)^11 := by
    calc
      _ ≤ (n:ℝ) * (1/(n:ℝ)^12) := by gcongr
      _ = 1/(n:ℝ)^11 := by field_simp
      _ ≤ _ := by gcongr; norm_num
  apply (heightHalf hn).trans
  unfold heightFloor
  linarith [small.1]

structure Lifts (A : LocalInput U n) (x : Position b) where
  degree : Fin b.count → ℕ
  valid : ∀ i, degree i+2 ≤ n ∧ |(degree i:ℝ)-n/2| ≤ 4*(n:ℝ)^(3/4:ℝ)+2
  inside : ∀ i, A.Input (degree i)
  outside : ∀ i, A.Input (degree i)
  entrance : x.B = A.B
  source : ∀ i, x.y i = A.y (inside i)
  inner : ∀ i, A.z (inside i) - A.y (inside i) ≤ x.di i
  outer : ∀ i, A.z (outside i) - A.y (outside i) ≤ x.dout i
  height : ℝ
  signed : Fin b.count → ℝ
  exactHeight : x.P = 1-height+∑ i, signed i
  small : A.smallAll → height ≤ 1/(n:ℝ)^12 ∧ ∀ i, -(1/(n:ℝ)^12) ≤ signed i

theorem bothBands (h : LocalNumeric (chosenPlan U) n) (A : LocalInput U n)
    (x : Position b) (w : Lifts A x) :
    x.P = x.B + ∑ i, (x.di i+x.dout i)/2 ∧
    0 ≤ x.P ∧ x.B+x.M+x.A ≤ (36*(n:ℝ)^2+11)*x.P ∧
      (36*(n:ℝ)^2+11)*x.P ≤ 100*(n:ℝ)^2*x.P := by
  apply position43W h
  by_cases s : A.smallAll
  · exact Or.inl (smallImages (localSize h) x w.height w.signed w.exactHeight (w.small s))
  right
  have f (i) (Y : A.Input (w.degree i)) :=
    (growth43 A h Y (w.valid i).1 (w.valid i).2).resolve_left s
  rw [w.entrance]
  rcases le_or_gt (threshold n) A.B with big|sm
  · left
    refine ⟨big,fun i => ?_⟩
    have a := ((f i (w.inside i)).resolve_right (fun p => p.1.not_ge big)).2
    have c := ((f i (w.outside i)).resolve_right (fun p => p.1.not_ge big)).2
    dsimp
    constructor <;> linarith [w.inner i,w.outer i]
  right
  have g (i) (Y : A.Input (w.degree i)) :=
    ((f i Y).resolve_left (fun p => sm.not_ge p.1)).2
  constructor
  · intro i
    rw [w.source]
    linarith [g i (w.inside i),w.inner i]
  · intro i
    have u := A.unit (w.outside i)
    have k : 0 ≤ mu (A.y (w.outside i))/(2*(n:ℝ)^2) :=
      div_nonneg (le_min u.1 (sub_nonneg.mpr u.2)) (by positivity)
    linarith [g i (w.outside i),w.outer i]

end PermExit1P3
