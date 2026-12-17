module

public import PermExit1P3.Mark

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset
variable {n : ℕ} {U : P3UpstreamInterface}

theorem rootTelescope (m : ℕ) (g l o : ℕ → ℝ) :
    (l 0 + o 0)/2 + ∑ i ∈ range m,
        ((g i+l (i+1)-l i)+(g i+o (i+1)-o i))/2 =
    (l m+o m)/2 + ∑ i ∈ range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,sum_range_succ]; linarith

theorem averageReserve {m : ℕ} (a b : Fin m → ℝ) (P B t : ℝ)
    (hB : 0 ≤ B) (tel : P = B+∑ i, (a i+b i)/2)
    (ha : ∀ i, 0 ≤ a i+t) (hb : ∀ i, 0 ≤ b i+t)
    (absorb : m*t ≤ B/2) :
    B/2 ≤ P ∧ ∀ i, a i+t ≤ 2*P := by
  have hr (i) : 0 ≤ (a i+b i)/2+t := by linarith [ha i,hb i]
  have hs : (∑ i, ((a i+b i)/2+t)) = P-B+m*t := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    linarith
  have k := sum_nonneg (s := univ) (fun i _ => hr i)
  refine ⟨by linarith, fun i => ?_⟩
  have hi := single_le_sum (s := univ) (f := fun i => (a i+b i)/2+t)
    (fun j _ => hr j) (mem_univ i)
  linarith [hb i]

theorem muShift {x y t : ℝ} (h : |x-y| ≤ t) : mu x ≤ mu y + t := by
  obtain ⟨a,b⟩ := abs_le.mp h
  unfold mu
  rcases le_total y (1-y) with e|e
  · rw [min_eq_left e]; linarith [min_le_left x (1-x)]
  · rw [min_eq_right e]; linarith [min_le_right x (1-x)]

structure Position (b : Bands n) where
  B : ℝ
  M : ℝ
  A : ℝ
  P : ℝ
  di : Fin b.count → ℝ
  dout : Fin b.count → ℝ
  y : Fin b.count → ℝ
  v : Fin b.count → ℝ
  last : Fin b.count
  prev : Fin b.count
  bp : ℝ
  bh : ℝ
  shifted : ℝ
  bounds : 0 ≤ B ∧ B ≤ 2 ∧ M ≤ 1/2 ∧ A ≤ 2
  tel : P = B + ∑ i, (di i+dout i)/2
  unit : ∀ i, 0 ≤ y i ∧ y i ≤ 1
  removeRoot : ∀ i, mu (v i) ≤ 2*mu (y i)
  attained : ∃ i, M = mu (v i)
  preceding : shifted = y prev + di prev ∧ mu bp ≤ 2*mu shifted
  terminal : bh ≤ y last + di last ∧ (v last ≤ 1/2 → y last ≤ 3/4)
  transition : A = mu (v last) + mu bp + if v last ≤ 1/2 then bh else 0

variable {b : Bands n}

theorem lastArrows (x : Position b) (hn : 3 ≤ n)
    (hi : ∀ i, mu (x.y i)/(2*(n:ℝ)^2) ≤ x.di i+x.B/(n:ℝ)^2)
    (ho : ∀ i, 0 ≤ x.dout i+x.B/(n:ℝ)^2) :
    0 ≤ x.P ∧ x.B+x.M+x.A ≤ (36*(n:ℝ)^2+11)*x.P := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have b0 := x.bounds.1
  have c (i) : 0 ≤ x.di i+x.B/(n:ℝ)^2 := by
    apply le_trans _ (hi i)
    exact div_nonneg (le_min (x.unit i).1 (sub_nonneg.mpr (x.unit i).2)) (by positivity)
  have pay := (smallAbsorb b (by omega) x.B b0).2
  rw [mul_div_assoc] at pay
  obtain ⟨hB,hd⟩ := averageReserve _ _ _ _ _ x.bounds.1 x.tel c ho pay
  have hp : 0 ≤ x.P := by linarith
  have bt : 0 ≤ x.B/(n:ℝ)^2 := by positivity
  have bt' : x.B/(n:ℝ)^2 ≤ x.B :=
    div_le_self b0 (by nlinarith)
  have d (i) : |x.di i| ≤ 3*x.P := abs_le.mpr ⟨by linarith [c i],by linarith [hd i]⟩
  have u (i) : mu (x.y i) ≤ 4*(n:ℝ)^2*x.P := by
    have a := (div_le_iff₀ (by positivity)).mp ((hi i).trans (hd i))
    linarith
  have v (i) : mu (x.v i) ≤ 8*(n:ℝ)^2*x.P := by linarith [x.removeRoot i,u i]
  obtain ⟨m,hm⟩ := x.attained
  have a : |x.shifted-x.y x.prev| ≤ 3*x.P := by
    rw [x.preceding.1,add_sub_cancel_left]; exact d _
  have k := muShift a
  have endBound : (if x.v x.last ≤ 1/2 then x.bh else 0) ≤
      (12*(n:ℝ)^2+3)*x.P := by
    split
    next h =>
      have h1 := x.terminal.2 h
      have l : x.y x.last ≤ 3*mu (x.y x.last) := by
        unfold mu
        rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
        exact le_min (by linarith [(x.unit x.last).1]) (by linarith)
      linarith [x.terminal.1,u x.last,(abs_le.mp (d x.last)).2]
    next => positivity
  refine ⟨hp,?_⟩
  rw [x.transition]
  linarith [v m,v x.last,u x.prev,x.preceding.2]

theorem position43W (h : LocalNumeric (chosenPlan U) n) (x : Position b)
    (branches : 1/2 ≤ x.P ∨
      (threshold n ≤ x.B ∧
        ∀ i, let t := (activeCoarse U n h).C_big * Real.log n / n
             0 ≤ x.di i+t ∧ 0 ≤ x.dout i+t) ∨
      ((∀ i, mu (x.y i)/(2*(n:ℝ)^2) ≤ x.di i+x.B/(n:ℝ)^2) ∧
        ∀ i, 0 ≤ x.dout i+x.B/(n:ℝ)^2)) :
    x.P = x.B + ∑ i, (x.di i+x.dout i)/2 ∧
    0 ≤ x.P ∧ x.B+x.M+x.A ≤ (36*(n:ℝ)^2+11)*x.P ∧
      (36*(n:ℝ)^2+11)*x.P ≤ 100*(n:ℝ)^2*x.P := by
  have hn := localSize h
  obtain ⟨_,hb,hm,ha⟩ := x.bounds
  have r : 0 ≤ x.P ∧ x.B+x.M+x.A ≤ (36*(n:ℝ)^2+11)*x.P := by
    rcases branches with small | ⟨large,steps⟩ | ⟨hi,ho⟩
    · have g := gammaCap (by omega : 2 ≤ n) hb hm ha (Or.inl small)
      exact ⟨by linarith,g.1.trans g.2⟩
    · have pay := coarseAbsorb h b x.B large
      rw [mul_assoc, mul_div_assoc] at pay
      have a := (averageReserve _ _ _ _ _ x.bounds.1 x.tel (fun i => (steps i).1)
        (fun i => (steps i).2) pay).1
      have g := gammaCap (by omega : 2 ≤ n) hb hm ha (Or.inr (by linarith : threshold n/2 ≤ x.P))
      exact ⟨by linarith [x.bounds.1],g.1.trans g.2⟩
    · exact lastArrows x hn hi ho
  refine ⟨x.tel,r.1,r.2,mul_le_mul_of_nonneg_right ?_ r.1⟩
  have k : (3:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

end PermExit1P3
