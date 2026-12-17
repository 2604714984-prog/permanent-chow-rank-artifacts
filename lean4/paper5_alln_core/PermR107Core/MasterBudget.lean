module

public import Mathlib.Analysis.Real.Sqrt
public import PermR107Core.Table
public import PermR107Core.BudgetProducts
public import PermR107Core.BudgetPascal
public import PermR107Core.BudgetProfile

/-! # Paper 6, §3

The inputs are the ranks of the joint apolar images, the multiplication
inclusions and the common-quadric injections. All spaces may be written
in arbitrary bases. In particular no direct sum description of the joint
image, surjectivity onto a Boolean algebra, or choice of an independent
slot family is assumed. -/

@[expose] public section
noncomputable section
namespace PermR107Core
open Module

abbrev Coordinates (K : Type*) (d : ℕ) := Fin d → K

/-- A family of perfect pairings (including the parent coefficients), their
restrictions to the projection pairs, and embeddings of the two joint images
in those products. The same construction is used a second time inside a
parent with the complementary intersection-size blocks. -/
structure PairedBlocks (K ι : Type*) [Field K] [Fintype ι]
    (C : ι → ℕ) (d₁ d₂ : ℕ) where
  L : ι → ℕ
  R : ι → ℕ
  top : ∀ i, Coordinates K (C i) →ₗ[K] Dual K (Coordinates K (C i))
  perfect : ∀ i, finrank K (LinearMap.range (top i)) = C i
  l : ∀ i, Coordinates K (L i) →ₗ[K] Coordinates K (C i)
  r : ∀ i, Coordinates K (R i) →ₗ[K] Coordinates K (C i)
  hl : ∀ i, Function.Injective (l i)
  hr : ∀ i, Function.Injective (r i)
  left : Coordinates K d₁ →ₗ[K] (∀ i, Coordinates K (L i))
  right : Coordinates K d₂ →ₗ[K] (∀ i, Coordinates K (R i))
  hleft : Function.Injective left
  hright : Function.Injective right

variable {K ι : Type*} [Field K] [Fintype ι] {C : ι → ℕ} {d₁ d₂ : ℕ}

namespace PairedBlocks
variable (B : PairedBlocks K ι C d₁ d₂)

def restricted (i : ι) := (B.r i).dualMap.comp ((B.top i).comp (B.l i))
def cost (i : ι) := B.L i + B.R i - finrank K (LinearMap.range (B.restricted i))
def jointRank := finrank K (LinearMap.range
    (B.right.dualMap.comp ((sumPairing B.restricted).comp B.left)))

theorem joint_le : d₁ + d₂ ≤ B.jointRank + ∑ i, B.cost i := by
  have h := endpoint_from_pullback B.restricted B.left B.right B.hleft B.hright
    (d := B.jointRank) rfl
  simpa only [Coordinates,finrank_pi,Fintype.card_fin,cost] using h

theorem cost_le (i : ι) : B.cost i ≤ min (C i) (B.L i + B.R i) := by
  have h := endpoint_cost_minimal (B.top i) (B.l i) (B.r i) (B.hl i) (B.hr i)
  rw [B.perfect] at h
  simp only [Coordinates,finrank_pi,Fintype.card_fin,Nat.add_sub_cancel] at h
  exact le_min h (Nat.sub_le _ _)

/-- Eq. (endprice) including actual-image pairing rank. -/
theorem price_le (i : ι) (hc : 0 < C i) :
    (B.cost i : ℝ) / C i ≤ min 1 (((B.L i:ℝ) + B.R i) / C i) := by
  have h := le_min_iff.mp (B.cost_le i)
  refine le_min ((div_le_one (by positivity : (0:ℝ) < C i)).mpr (by exact_mod_cast h.1))
    (div_le_div_of_nonneg_right ?_ (by positivity))
  exact_mod_cast h.2

end PairedBlocks

/-- A single projected layer embeds into the product of its blocks. -/
theorem layer_projection_bound (Z : ι → ℕ)
    (l : Coordinates K d₁ →ₗ[K] (∀ i, Coordinates K (Z i))) (hl : Function.Injective l) :
    d₁ ≤ ∑ i, Z i := by
  have h := LinearMap.finrank_le_finrank_of_injective hl
  rw [finrank_pi_fintype K (M := fun i => Coordinates K (Z i))] at h
  simpa [Coordinates,finrank_pi] using h

/-- Lemma 2, in block coordinates. The adaptive outer-envelope hypothesis of
the scalar lemma follows from the actual pullback and the block maps. -/
theorem blockwise_lowrank_from_pairing {n a r e j V X : ℕ}
    (ha : a ≤ n) (he : e ≤ n) (hj : j ≤ n)
    (B : PairedBlocks K (Fin (a+1)) (fun t => outside n a e t * a.choose t) d₁ d₂)
    (Z : ℕ → ℕ) (l : Coordinates K X →ₗ[K] (∀ t : Fin (a+1), Coordinates K (Z t)))
    (hl : Function.Injective l) (hV : V ≤ X)
    (hL : ∀ t, B.L t ≤ outside n a e t * blockCap a r t)
    (hR : ∀ t, B.R t ≤ outside n a e t * blockCap a r (a-t.val))
    (hZ : ∀ t ≤ a, Z t ≤ outside n a j t * blockCap a r t) :
    (↑(d₁+d₂-B.jointRank) : ℝ) / n.choose e ≤ 1 - blockDiscount n a r e ∧
    (V : ℝ) / n.choose j ≤ X / (n.choose j : ℝ) ∧
    (X : ℝ) / n.choose j ≤
      (∑ t ∈ Finset.range (a+1), (outside n a j t : ℝ) * blockCap a r t) / n.choose j := by
  let L := fun t : ℕ => if ht : t < a+1 then B.L ⟨t,ht⟩ else 0
  let R := fun t : ℕ => if ht : t < a+1 then B.R ⟨t,ht⟩ else 0
  apply blockwise_lowrank_envelope ha hj he L R Z V X
  · intro t ht
    simpa [L,ht] using hL ⟨t,Nat.lt_succ_of_le ht⟩
  · intro t ht
    simpa [R,ht] using hR ⟨t,Nat.lt_succ_of_le ht⟩
  · exact hZ
  · rw [← Fin.sum_univ_eq_sum_range]
    exact layer_projection_bound _ l hl
  · exact hV
  · intro use
    rw [← Fin.sum_univ_eq_sum_range]
    refine le_trans (Nat.sub_le_iff_le_add'.mpr B.joint_le) (Finset.sum_le_sum (fun i _ => ?_))
    have h := le_min_iff.mp (B.cost_le i)
    simp only [L,R,dite_eq_left i.isLt,Fin.eta]
    split
    · exact h.1
    · exact h.2

abbrev IncrementTable (K ι : Type*) [Field K] (n : ℕ) :=
    ι → (j : ℕ) → Submodule K (Coordinates K (n.choose j))

def width {n : ℕ} (V : IncrementTable K ι n) (j : ℕ) := ∑ i, finrank K (V i j)

def incrementPay {n : ℕ} (V : IncrementTable K ι n)
    (Y : ι → (j : ℕ) → Submodule K (Coordinates K (n.choose (j+2))))
    (w : ℕ → ℝ) (i : ι) :=
  arrowPay n w (fun j => finrank K (V i j)) (fun j => finrank K (Y i j))

/-- Proposition 1, eq. (masterA), over any characteristic-zero field.
The differences of ordered widths and the rank of the apolar pullback are
the two independent rank identities of the true table. -/
theorem master_weighted_budget [CharZero K] {n s : ℕ}
    (hn : 2 ≤ n) (hs : s = n/2) (w : ℕ → ℝ)
    (hw : ∀ j ≤ n, 0 ≤ w j ∧ w j ≤ 1) (hsym : ∀ j ≤ n, w (n-j) = w j)
    (h₀ : w s = 1) (h₁ : w (s+1) = 1)
    (V N : IncrementTable K ι n)
    (Y : ι → (j : ℕ) → Submodule K (Coordinates K (n.choose (j+2))))
    (hquot : ∀ j ≤ n, width V j = n.choose j ^ 2 + width N j)
    (hideal : ∀ i j, j < s → Y i j ≤ N i (j+2))
    (hinj : ∀ i j, j < s → ∃ Q : V i j →ₗ[K] Y i j, Function.Injective Q)
    (B : ∀ e, e = s ∨ e = s+1 →
      PairedBlocks K ι (fun _ => n.choose e) (width V e) (width V (n-e)))
    (hp : ∀ e h, (B e h).jointRank = n.choose e ^ 2) :
    (2:ℝ)^(n-1) * weightMass n w ≤
      ∑ i, ((((B s (.inl rfl)).cost i : ℝ) / layerSize n s +
        ((B (s+1) (.inr rfl)).cost i : ℝ) / layerSize n (s+1)) / 2 +
        ∑ j ∈ Finset.range s, incrementPay V Y w i j) := by
  let E := fun i e => if h : e=s ∨ e=s+1 then ((B e h).cost i : ℝ) else 0
  have hb : ∀ e (he : e=s ∨ e=s+1),
      (∑ i, (finrank K (V i e) : ℝ)) + (∑ i, (finrank K (V i (n-e)) : ℝ)) ≤
        layerSize n e ^ 2 + ∑ i, E i e := by
    intro e he
    have h := (B e he).joint_le
    rw [hp e he] at h
    simp only [E, dite_eq_left he, layerSize]
    unfold width at h
    exact_mod_cast h
  have h := master_weighted_budget_dimensions hn hs w hw hsym h₀ h₁
    (fun i j => finrank K (V i j)) (fun i j => finrank K (N i j))
    (fun i j => finrank K (Y i j)) E
    (fun i j => by positivity) (fun i j => by positivity) (by
      intro j hj
      rw [sub_eq_iff_eq_add]
      unfold layerSize
      have h := hquot j hj
      unfold width at h
      exact_mod_cast h)
    (fun i j hj => Nat.cast_le.mpr (Submodule.finrank_mono (hideal i j hj)))
    (fun i j hj => by
      obtain ⟨Q,hQ⟩ := hinj i j hj
      exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hQ)) hb
  simpa [E,incrementPay] using h

end PermR107Core

namespace PermR107Core
open Finset

noncomputable def upperDegree (n : ℕ) :=
  ⌊((n : ℝ) + Real.sqrt (64 * (n:ℝ) / 25)) / 2⌋₊

theorem degree_window {j n : ℕ} (hj : j ≤ n)
    (hl : (n:ℝ)/2 - 4/5 * Real.sqrt n ≤ j) (hu : (j:ℝ) ≤ (n:ℝ)/2 + 1) :
    (n-1)/2 ≤ n-j ∧ n-j ≤ upperDegree n ∧ upperDegree n ≤ n := by
  have hn : 0 ≤ (n:ℝ) := by positivity
  have h : Real.sqrt (64 * (n:ℝ) / 25) = 8 / 5 * Real.sqrt n := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    linarith only [Real.sq_sqrt hn]
  unfold upperDegree
  rw [h]
  refine ⟨?_, Nat.le_floor ?_, Nat.le_of_lt_succ ?_⟩
  · have he : 2*j ≤ n+2 := by exact_mod_cast (show 2*(j:ℝ) ≤ n+2 by linarith)
    omega
  · rw [Nat.cast_sub hj]
    linarith
  · rw [Nat.floor_lt (by positivity)]
    push_cast
    nlinarith [sq_nonneg (Real.sqrt n - 4/5), Real.sq_sqrt hn]

/-- Lemma 3 with the actual complementary endpoints, the exact floor for k
and a partition into affine segments. Only (107-13) and the two endpoint
checks are needed from the capacity calculation. -/
theorem capacity_to_profile {n j : ℕ} {γ x : ℝ} (M : Matroid (Fin n)) (D : ℕ → ℝ)
    (hn : 0 < n) (hj : j ≤ n) (hx : γ < x)
    (hl : (n:ℝ)/2 - 4/5 * Real.sqrt n ≤ j) (hu : (j:ℝ) ≤ (n:ℝ)/2 + 1)
    (hz : D 0 = 0) (hend : D n ≤ n)
    (hmono : ∀ a ≤ n, D a ≤ D n)
    (hchord : ∀ a ≤ n, (a:ℝ) * D n ≤ n * D a)
    (hpos : ∀ A : Finset (Fin n), A.Nonempty → 1 ≤ slotRank M A)
    (hcap : ∀ A : Finset (Fin n), A.Nonempty →
      x ≤ (∑ t ∈ range (A.card+1), (outside n A.card j t : ℝ) *
        blockCap A.card (slotRank M A) t) / n.choose j)
    (hcheck : ∀ a : ℕ, 1 ≤ a → a ≤ n →
      let r := ⌈((a:ℝ)-D a)/2⌉₊-1
      1 ≤ r → capRatio n a r ((n-1)/2) ≤ γ ∧ capRatio n a r (upperDegree n) ≤ γ)
    {ι : Type*} [Fintype ι] (J : ι → Finset ℕ) (δ : ι → ℝ)
    (hdis : Set.PairwiseDisjoint (↑(univ : Finset ι)) J)
    (hc : univ.biUnion J = range n)
    (hlen : ∀ i, 0 < (J i).card)
    (hlin : ∀ i t, t ∈ J i → D (t+1)-D t = δ i / (J i).card) :
    let k := ⌊((n:ℝ)-D n)/2⌋₊
    ∃ π ∈ marginals M k, IsMinOn sqNorm (marginals M k) π ∧
      (∀ i, π i ≤ 1/2) ∧ (∑ i, (π i - k/(n:ℝ))^2) ≤
        (∑ i, (δ i)^2 / (4*(J i).card)) - D n ^ 2 / (4*n) := by
  intro k
  obtain ⟨h₁,h₂,h₃⟩ := degree_window hj hl hu
  have hR (A : Finset (Fin n)) : ((A.card:ℝ)-D A.card)/2 ≤ slotRank M A := by
    rcases A.eq_empty_or_nonempty with h|h
    · simp [h,hz]
    have hA : A.card ≤ n := by simpa using card_le_univ A
    refine defect_rank_boundary hA h₁ h₂ h₃ (hpos A h) ?_ hx
      (hcheck A.card (card_pos.mpr h) hA)
    rw [cap_complement hA (Nat.sub_le n j), Nat.sub_sub_self hj]
    exact hcap A h
  rw [← segment_variance D J δ hdis hc hlen hlin]
  exact defect_profile_marginal M D hn hz hmono hchord hR
    (Nat.floor_le (by linarith))

end PermR107Core
