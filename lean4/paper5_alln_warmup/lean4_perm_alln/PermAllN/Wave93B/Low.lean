module
public import PermAllN.Wave93B.Shapes
public import PermAllN.Wave93B.Flow900
public import PermAllN.Wave93B.Flow830
public import PermAllN.Wave93B.Flow740
public import PermAllN.Wave93B.Flow650
public import PermAllN.Wave93B.Flow644
public import PermAllN.Wave93B.Flow554

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

theorem low_growth {j v} {F H O : Finset (Face n)}
    (hj : (j=1 ∧ v=13 ∧ 13 ≤ n) ∨ (j=2 ∧ v=2 ∧ 12 ≤ n) ∨ (j=3 ∧ v=0 ∧ 11 ≤ n))
    (hf : ∀ S ∈ F, S.card = j) (hh : ∀ S ∈ H, S.card = 2)
    (ho : ∀ S ∈ O, S.card = j+2) (hc : Covers F H O) (hm : n.choose 2-H.card ≤ 8) :
    2 * n.choose (j+2) * F.card ≤ 2 * n.choose j * O.card + v * F.card := by
  obtain ⟨A,B,C,ha,hb,hc',fa,fb,fc,he,hu⟩ := stabilize hf hh ho hc
  obtain ⟨h,hh',hg⟩ := classify8 (by omega) fb hu (by omega)
  rw [← ha,← hc']
  rcases hh' with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hj with ⟨rfl,rfl,hn⟩|⟨rfl,rfl,hn⟩|⟨rfl,rfl,hn⟩
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows900_1
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows900_2
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows900_3
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows830_1
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows830_2
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows830_3
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows740_1
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows740_2
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows740_3
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows650_1
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows650_2
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows650_3
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows644_1
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows644_2
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows644_3
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows554_1
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows554_2
  · exact transport fa fc he (by unfold Shape.sorted;decide) hg (by decide) hn flows554_3

variable {K I : Type*} [Field K] {L : I → Parent K n}
theorem low_local (L : I → Parent K n) (i : I) (s : Finset I) {j v}
    (hj : (j=1 ∧ v=13 ∧ 13 ≤ n) ∨ (j=2 ∧ v=2 ∧ 12 ≤ n) ∨ (j=3 ∧ v=0 ∧ 11 ≤ n))
    (hy : n.choose 2-y (L i) ≤ 8) :
    2*n.choose (j+2)*finrank K (slice (W L j) s i) ≤
      2*n.choose j*finrank K (slice (M L (j+2)) s i) + v*finrank K (slice (W L j) s i) := by
  have e := low_growth hj (fun _ h => leader_size h) (fun _ h => leader_size h)
    (fun _ h => leader_size h) (physical_cover L s i j) (by rw [leaders_card];exact hy)
  rwa [leaders_card,leaders_card] at e

variable [Fintype I] [LinearOrder I]

theorem low_joint {j v}
    (hj : (j=1 ∧ v=13 ∧ 13 ≤ n) ∨ (j=2 ∧ v=2 ∧ 12 ≤ n) ∨ (j=3 ∧ v=0 ∧ 11 ≤ n))
    (hy : ∀ i, n.choose 2-y (L i) ≤ 8) :
    2*n.choose (j+2)*width L j ≤ 2*n.choose j*finrank K (M L (j+2)) + v*width L j := by
  change _ * finrank K (W L j) ≤ _ + _ * finrank K (W L j)
  rw [← slice_sum (W L j),← slice_sum (M L (j+2)),mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => low_local L i _ hj (hy i)

theorem grows_three (hn : 11 ≤ n) (hy : ∀ i, n.choose 2-y (L i) ≤ 8) :
    Grows L 3 := by
  have e := low_joint (j := 3) (v := 0) (by omega) hy
  rw [zero_mul,add_zero,mul_assoc,mul_assoc, mul_comm (n.choose (3+2)),mul_comm (n.choose 3)] at e
  exact Nat.le_of_mul_le_mul_left e (by decide)

end PermAllN.Wave93B

