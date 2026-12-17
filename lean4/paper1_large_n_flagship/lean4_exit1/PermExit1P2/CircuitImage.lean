module

public import PermExit1P2.CircuitRank
public import PermExit1P2.HeadCosts

@[expose] public section
noncomputable section
namespace Perm86.P2.Circuit
open Real Finset Module Submodule
universe u
variable {K : Type u} [Field K] [CharZero K] {n j : ℕ} {t i : Fin n}

variable {I : P2BridgeInterface K n} {L : Parent K n} {n2 : 2 ≤ n}

def powerRead (L : Parent K n) (j : ℕ) (g : Module.Dual K (Fin n × Fin n → K)) :
    Layer K n j := fun S => ∏ i ∈ S.val, g (L i)

/-- 一次方向的所有逐字乘积读数都在同次数的实际像中。 -/
def Powers (I : P2BridgeInterface K n) (L : Parent K n) :=
  ∀ j ≤ n, ∀ g, powerRead L j g ∈ I.phi L j

theorem available {R : Type u} [CommRing R] [Algebra K R]
    (linear : (Fin n × Fin n → K) →ₗ[K] R)
    (lift : ∀ g : Module.Dual K (Fin n × Fin n → K),
      ∃ f : R →ₐ[K] K, ∀ x, f (linear x) = g x)
    (dual : ∀ j ≤ n, ∀ F : R →ₗ[K] K,
      (fun S : Word n j => F (∏ i ∈ S.val, linear (L i))) ∈ I.phi L j) :
    Powers I L := by
  intro j hj g
  obtain ⟨f,h⟩ := lift g
  have d := dual j hj f.toLinearMap
  simp only [AlgHom.toLinearMap_apply,map_prod,h] at d
  exact d

theorem single (w : Powers I (columns K t)) (lo : 2 ≤ j) (hi : j ≤ n)
    (S : Word n j) : Pi.single S 1 ∈ I.phi (columns K t) j := by
  obtain ⟨g,d⟩ := detect K t S.val (by rw [S.property];exact lo)
  let f := powerRead (columns K t) j g
  have h : f S ≠ 0 := prod_ne_zero_iff.mpr fun i hi => (d i).mpr hi
  have e : Pi.single S 1 = (f S)⁻¹ • f := by
    funext T
    by_cases a : T=S
    · simp [a,h]
    have b : f T = 0 := by
      by_contra u
      have v : T.val ⊆ S.val := fun i hi => (d i).mp (prod_ne_zero_iff.mp u i hi)
      exact a (Subtype.ext (eq_of_subset_of_card_le v (by rw [S.property,T.property])))
    simp [a,b]
  rw [e]
  exact smul_mem _ _ (w j hi g)

theorem whole (w : Powers I (columns K t)) (lo : 2 ≤ j) (hi : j ≤ n) :
    I.phi (columns K t) j = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  have e : y = ∑ S : Word n j, y S • Pi.single S (1:K) := by
    funext T
    rw [Finset.sum_apply,sum_eq_single T]
    · simp
    · intro S _ h;simp [Ne.symm h]
    simp
  rw [e]
  exact sum_mem fun S _ => smul_mem _ _ (single w lo hi S)

theorem headZero (A : LocalInput I (columns K t) n2)
    (w : Powers I (columns K t)) (laws : ColumnLaws I (columns K t)) : A.B=0 := by
  unfold LocalInput.B
  apply sum_eq_zero
  intro a _
  let j := A.heads a
  let U := I.outer (columns K t) j (A.head_le a)
  have h : j ≤ n := A.head_le a
  have l : 2 ≤ n-j := by
    have g := (A.legal a).2
    have e := A.complement
    unfold j
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> omega
  have g := laws.pairing j h
  rw [whole w l (by omega),dim,dim,finrank_top] at g
  have u : finrank K (Layer K n (n-j)) = n.choose j := by
    unfold Layer
    rw [finrank_pi,Fintype.card_congr (layerWords n (n-j)), Fintype.card_coe,
      card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_symm h]
  rw [u] at g
  have z : dim U=0 := by unfold U dim;linarith
  have q : dim (I.phi (columns K t) j ⊓ U)=0 := le_antisymm
    ((dim_mono inf_le_right).trans z.le) (by unfold dim;positivity)
  change (dim (I.phi (columns K t) j ⊓ U)+dim U)/_ = 0
  rw [q,z,zero_add,zero_div]

theorem counter (A : LocalInput I (columns K t) n2)
    (w : Powers I (columns K t)) (laws : ColumnLaws I (columns K t)) :
    A.B=0 ∧ nullity (columns K t) univ=1 ∧
    bernOver univ (1/256) (dependentEvent (columns K t)) = (1/256:ℝ)^n ∧
    18*A.B < bernOver univ (1/256) (dependentEvent (columns K t)) := by
  have h := headZero A w laws
  exact ⟨h,full K t,circuitRate _ _ (circuit K t),zeroHeadCircuit A h (circuit K t)⟩

