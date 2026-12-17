module

public import PermExit1P2.Signed

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

/-- T_j 为同一方向构造的过滤密度，V 为首层缺席投影密度。 -/
structure DirectionData (m u ε : ℝ) (b L : ℕ) (y z : ℕ → ℝ)
    (V γ : ℝ) (T : ℕ → ℝ) : Prop where
  positive : 1 ≤ L
  within : L+1 ≤ b
  near : |u/m-1/2| ≤ 1/(50*(L:ℝ))
  excess : 0 ≤ γ ∧ γ ≤ 1/(10*(L:ℝ))
  start : T 0 = z 0
  loss : ∀ j < L, z 0-j*ε ≤ T j
  embed : ∀ j ≤ L, T j ≤ y (j+1)
  ratio : ∀ j < L, 0 < m-1-u-j ∧ (u+j+1)/(m-1-u-j) ≤ 1+γ
  rank : ∀ j < L, V ≤ z (j+1)+T (j+1)-z 0+2*((j:ℝ)+1)*ε+
    (u+j+1)/(m-1-u-j)*(y (j+1)-T j)

def errorCap (m u ε : ℝ) (b : ℕ) (y z : ℕ → ℝ) :=
  localGap m u y z b-localGap m u y z 0+(2*b+4)*ε

variable {m u ε V γ : ℝ} {b L : ℕ} {y z T : ℕ → ℝ}

theorem ReadBand.upper (h : ReadBand m u ε b y z) {j : ℕ} (hj : j ≤ b) :
    let E := errorCap m u ε b y z
    y j ≤ y 0+4*E ∧ z j ≤ z 0+4*E ∧ j*ε ≤ E := by
  have g := h.monotoneShift j b hj le_rfl
  obtain ⟨a,d,e⟩ := h.segment j hj
  have w := mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ) ≤ b) h.error
  have l := mul_nonneg (Nat.cast_nonneg j) h.error
  have p := h.basic.1
  dsimp only [errorCap]
  refine ⟨?_,?_,?_⟩ <;> linarith [h.error]

theorem DirectionData.one (h : DirectionData m u ε b L y z V γ T) (a : ReadBand m u ε b y z)
    (j : ℕ) (hj : j < L) :
    V ≤ y 0+T (j+1)-T j + γ*max (y 0-z 0) 0 + 15*errorCap m u ε b y z := by
  have hL : (1:ℝ) ≤ L := by exact_mod_cast h.positive
  have hb := h.within
  have hγ : γ ≤ 1 := h.excess.2.trans ((div_le_one (by linarith)).mpr (by linarith))
  have g := (h.rank j hj).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (h.ratio j hj).2 (sub_nonneg.mpr (h.embed j hj.le))))
  obtain ⟨e,f,o⟩ := a.upper (show j+1 ≤ b by omega)
  have r := (a.upper (show j ≤ b by omega)).2.2
  push_cast at o
  have d : y (j+1)-T j ≤ max (y 0-z 0) 0 + 5*errorCap m u ε b y z := by
    linarith [h.loss j hj,le_max_left (y 0-z 0) 0]
  have i := mul_le_mul_of_nonneg_left d h.excess.1
  have c := mul_le_mul_of_nonneg_right hγ
    (show 0 ≤ errorCap m u ε b y z from a.basic.2.1)
  linarith

theorem DirectionData.telescoped (h : DirectionData m u ε b L y z V γ T)
    (a : ReadBand m u ε b y z) :
    V-z 0 ≤ (1+1/(L:ℝ)+γ)*max (y 0-z 0) 0 + 19*errorCap m u ε b y z := by
  let E := errorCap m u ε b y z
  let d := max (y 0-z 0) 0
  have eh : 0 ≤ E := a.basic.2.1
  have g : ∑ _j ∈ range L, (V-y 0-γ*d-15*E) ≤ ∑ j ∈ range L, (T (j+1)-T j) :=
    sum_le_sum fun j hj => by
      unfold d E
      linarith only [h.one a j (mem_range.mp hj)]
  rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub T, h.start] at g
  have hL : (1:ℝ) ≤ L := by exact_mod_cast h.positive
  have l : (0:ℝ) < L := by linarith
  apply le_of_mul_le_mul_left _ l
  have hx : y 0-z 0 ≤ d := le_max_left _ _
  have hk : y (L+1) ≤ y 0+4*E := (a.upper h.within).1
  change _ ≤ (L:ℝ)*((1+1/(L:ℝ)+γ)*d+19*E)
  rw [show (L:ℝ)*((1+1/(L:ℝ)+γ)*d+19*E) = (L:ℝ)*((1+γ)*d+19*E)+d by field_simp;ring]
  linarith only [g,hk,h.embed L le_rfl,hx,mul_le_mul_of_nonneg_left hx l.le,
    mul_le_mul_of_nonneg_right hL eh]

theorem DirectionData.reverse (h : DirectionData m u ε b L y z V γ T)
    (a : ReadBand m u ε b y z) :
    -(1+3/(L:ℝ))*max (y 0-z 0) 0 - 60*errorCap m u ε b y z ≤
      y 0-z 0-(V-z 0)/(u/m) := by
  have hL : (1:ℝ) ≤ L := by exact_mod_cast h.positive
  have lp : (0:ℝ) < L := by linarith
  have hl := (abs_le.mp h.near).1
  have hg : 1/(50*(L:ℝ)) ≤ 1/50 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ht : 12/25 ≤ u/m := by linarith
  have hp : 0 < u/m := by linarith
  have e : 1+1/(L:ℝ)+γ ≤ (2+3/(L:ℝ))*(u/m) := by
    have g := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3/(L:ℝ))
    have en : 1/(50*(L:ℝ)) = (1/(L:ℝ))/50 := by ring
    have eq : 1/(10*(L:ℝ)) = (1/(L:ℝ))/10 := by ring
    simp only [div_eq_mul_inv] at hl g en eq ⊢
    have q := h.excess.2
    simp only [div_eq_mul_inv] at q
    linarith [show 0 ≤ (L:ℝ)⁻¹ by positivity]
  let E := errorCap m u ε b y z
  let d := max (y 0-z 0) 0
  have he : 0 ≤ E := a.basic.2.1
  have hd : 0 ≤ d := le_max_right _ _
  have hneg : -(y 0-z 0) ≤ 3*E := (le_max_left _ _).trans a.basic.2.2.1
  have hy : d ≤ y 0-z 0+3*E := max_le (by linarith) (by linarith)
  have f : V-z 0 ≤ ((2+3/(L:ℝ))*d+57*E)*(u/m) := by
    have q : V-z 0 ≤ (1+1/(L:ℝ)+γ)*d+19*E := h.telescoped a
    linarith only [q,mul_le_mul_of_nonneg_right e hd,mul_le_mul_of_nonneg_right ht he,he]
  have hc := (div_le_iff₀ hp).mpr f
  change -(1+3/(L:ℝ))*d - 60*E ≤ _
  linarith only [hc,hy]

theorem skippedPotential {m u y₁ y₀ r k₁ k₀ : ℝ} (hm : 1 < m)
    (rank : mixMean (u/m) k₁ k₀ ≤ r) :
    mixMean (u/m) (k₁-(u-1)/(m-1)*y₁) (k₀-u/(m-1)*y₀) ≤
    r - u/m*mixMean (u/m) y₁ y₀+(u/m*(1-u/m)*(y₁-y₀))/(m-1) := by
  have hp : 0 < m := by linarith
  have hq : 0 < m-1 := by linarith
  apply le_trans _ (add_le_add (sub_le_sub rank le_rfl) le_rfl)
  apply le_of_eq
  unfold mixMean
  field_simp
  ring
