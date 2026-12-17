module

public import PermExit1P2.QuadLevels

@[expose] public section
noncomputable section
namespace Perm86.P2.Quad
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {src : P2NumericInterface} {e : EndPlan src}

variable {U : Flags n} {ξ : Fin n → ℝ} {J : Space K n 2} {I : Finset (Edge n)}

theorem cutPositive (e : EndPlan src) : 0 < e.quadratic.cut := by
  have h := cThreePos e
  exact lt_trans (by positivity) e.interior.2.1

def heavy (U : Flags n) (ξ : Fin n → ℝ) (D : ℝ) := U.filter fun i => 4*D < ξ i
def middle (U : Flags n) (ξ : Fin n → ℝ) (D : ℝ) := U.filter fun i => 1/4 ≤ ξ i ∧ ξ i ≤ 4*D
def low (U : Flags n) (ξ : Fin n → ℝ) (D : ℝ) := U.filter fun i => ξ i < -D

theorem tinyPartners (s : 0 ≤ ∑ i ∈ U, ξ i) (z : ∑ i ∈ U, max (ξ i) 0 = (U.card:ℝ)) :
    ((low U ξ e.quadratic.cut).card:ℝ) ≤ e.quadratic.c₃*U.card/8 := by
  let D := e.quadratic.cut
  have h : ∑ i ∈ U, (if ξ i < -D then D else 0) ≤ ∑ i ∈ U, (max (ξ i) 0-ξ i) := by
    apply sum_le_sum
    intro i _
    split <;> linarith [le_max_right (ξ i) 0,le_max_left (ξ i) 0]
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_sub_distrib,z] at h
  have a := mul_le_mul_of_nonneg_right e.interior.2.1.le
    (Nat.cast_nonneg (α:=ℝ) (low U ξ D).card)
  have d := cThreePos e
  have b : 8*(low U ξ D).card ≤ e.quadratic.c₃*(D*(low U ξ D).card) := by
    rw [div_mul_eq_mul_div] at a
    linarith only [(div_le_iff₀ d).mp a]
  change (↑(low U ξ D).card:ℝ)*D ≤ _ at h
  linarith only [b,mul_le_mul_of_nonneg_left (show (↑(low U ξ D).card:ℝ)*D ≤ U.card by linarith) d.le]

theorem heavyCounts (v : ranks J U e) (g : greedy J U ξ I)
    (s : 0 ≤ ∑ i ∈ U, ξ i) (z : ∑ i ∈ U, max (ξ i) 0 = (U.card:ℝ))
    (t : ℝ) (ht : 0 ≤ t) :
    e.quadratic.c₃*U.card/4*((heavy U ξ e.quadratic.cut).filter fun i => t ≤ ξ i/2).card ≤
    ((I.filter fun A => t < weight ξ A).card:ℝ) := by
  let D := e.quadratic.cut
  let S := (heavy U ξ D).filter fun i => t ≤ ξ i/2
  let B := low U ξ D
  let P := (inside U).filter fun A => t < weight ξ A
  let F := (meets U S).filter fun A => ¬ t < weight ξ A
  have hu : S ⊆ U := (filter_subset _ _).trans (filter_subset _ _)
  have pairs : F.card ≤ S.card*B.card := by
    apply pairSize
    intro A h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨mem,i,hi,is⟩ := mem_filter.mp ha
    obtain ⟨j,ne,eq⟩ := partner A hi
    refine ⟨i,is,j,mem_filter.mpr ⟨(mem_filter.mp mem).2 (by rw [eq];simp),?_⟩,eq⟩
    have y : 4*D < ξ i := (mem_filter.mp (mem_filter.mp is).1).2
    have w : t ≤ ξ i/2 := (mem_filter.mp is).2
    have ie : weight ξ A = ξ i+ξ j := by simp [weight,eq,ne]
    linarith
  have cover : meets U S ⊆ P ∪ F := by
    intro A ha
    by_cases m : t < weight ξ A
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ha).1,m⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ha,m⟩)
  have ub := (rankMono J cover).trans ((rankJoin J P F).trans
    (add_le_add le_rfl (rankSize J F)))
  have loss : (F.card:ℝ) ≤ S.card*(e.quadratic.c₃*U.card/8) := by
    have p : (F.card:ℝ) ≤ S.card*(B.card:ℝ) := by exact_mod_cast pairs
    exact p.trans (mul_le_mul_of_nonneg_left (tinyPartners s z) (by positivity))
  have u : (U.card:ℝ) ≤ n := by exact_mod_cast (show U.card ≤ n by simpa using card_le_univ U)
  have d := cThreePos e
  have a := mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ e.quadratic.c₃*S.card)
  rw [← g.2.2.2 t ht]
  change e.quadratic.c₃*U.card/4*S.card ≤ rank J P
  linarith only [ub,loss,a,v.1 S hu,show 0 ≤ e.quadratic.c₃*U.card*S.card by positivity]

