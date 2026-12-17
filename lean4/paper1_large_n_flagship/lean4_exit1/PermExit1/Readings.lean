module

public import PermExit1.Columns
public import PermExit1.Target
public import PermExit1.Lifts

/-! Restrict a single column family to the same preceding parents and target. -/
set_option maxHeartbeats 3200000
@[expose] public section
noncomputable section
namespace PermExit1
open LinearMap Module

universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def realize [CharZero K] (L : Parent K n) (j : ℕ) (hj : j ≤ n) :
    Qi L j hj ≃ₗ[K] range ((diff hj).flip (term L)) :=
  ((read L j hj).quotKerEquivOfSurjective (read_surj L j hj)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ (ker ((diff hj).flip (term L))) (read_ker L j hj) ≪≫ₗ
      ((diff hj).flip (term L)).quotKerEquivRange

theorem realize_read [CharZero K] (L : Parent K n) (j : ℕ) (hj : j ≤ n) (a : Op K n j) :
    (realize L j hj (read L j hj a)).val = diff hj a (term L) := by
  rw [realize, LinearEquiv.trans_apply, LinearEquiv.trans_apply, quotKerEquivOfSurjective_symm_apply]
  rfl

variable {L : ι → Parent K n} {hn : 2 ≤ n} (A : EvalFamily L hn)
  (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n)

abbrev EvalFamily.columns (j : ℕ) := columnSpace K n A.tagged j

def singleRead : A.columns j →ₗ[K] Qi (L i) j hj := (read (L i) j hj).comp (A.e i j)

def tupleSpace {τ : Type v} (K : Type u) [Field K] (V : τ → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] : ModuleCat.{max u v} K :=
  ModuleCat.of K (∀ i, V i)

def readingSpace (L : ι → Parent K n) (E : Finset ι) (j : ℕ) (hj : j ≤ n) :
    ModuleCat.{max u v} K := tupleSpace K (fun i : E => Qi (L i) j hj)

def readings : A.columns j →ₗ[K] readingSpace L E j hj :=
  LinearMap.pi fun i : E => singleRead A i j hj

def targetRead : A.columns j →ₗ[K] Hom K n (n-j) := ((diff hj).flip (target K n)).comp (A.π j)

def Vij := range ((singleRead A i j hj).domRestrict (ker (readings A E j hj)))
def Nij := range ((singleRead A i j hj).domRestrict
  (ker (readings A E j hj) ⊓ ker (targetRead A j hj)))

theorem mem_readings_ker (x : A.columns j) :
    x ∈ ker (readings A E j hj) ↔ ∀ t ∈ E, singleRead A t j hj x = 0 := by
  rw [mem_ker]
  change (fun t : E => singleRead A t j hj x) = (fun _ => 0) ↔ _
  rw [funext_iff]
  exact ⟨fun h t ht => h ⟨t,ht⟩, fun h t => h t t.property⟩

theorem ordinary_ker [CharZero K] (L : ι → Parent K n) (hn : 2 ≤ n) :
    ker (readings (ordinary L hn) E j hj) = IF L E j hj := by
  ext x
  rw [mem_readings_ker, IF]
  have aux (y : Op K n j) : y ∈ IF L E j hj ↔ ∀ t ∈ E, read (L t) j hj y = 0 := by
    simp only [IF, Submodule.mem_iInf, ← read_ker, mem_ker]
  exact (aux x).symm

theorem readings_contact [CharZero K] (sur : Function.Surjective (A.π j)) :
    let B := readings A E j hj
    let C := targetRead A j hj
    contact B C + rk (stack B C) = rk B + rk C ∧
    rk (B.domRestrict (ker C)) + contact B C = rk B ∧
    rk (C.domRestrict (ker B)) + contact B C = (Cbin n j)^2 := by
  intro B C
  refine ⟨trueContact B C, (contact_eq B C).1, (contact_eq B C).2.trans ?_⟩
  unfold C targetRead rk
  rw [range_comp_of_range_eq_top _ (range_eq_top.mpr sur)]
  exact (board_basis K n j hj).2

theorem readings_insert [DecidableEq ι] :
    ker (readings A (insert i E) j hj) = ker (readings A E j hj) ⊓ ker (singleRead A i j hj) := by
  ext x
  rw [Submodule.mem_inf, mem_readings_ker, mem_readings_ker, mem_ker]
  simp [and_comm]

theorem increment [DecidableEq ι] :
    let B := readings A E j hj
    let D := readings A (insert i E) j hj
    let C := targetRead A j hj
    let v := finrank K (Vij A E i j hj)
    let b := finrank K (Nij A E i j hj)
    rk D = rk B + v ∧ rk (D.domRestrict (ker C)) = rk (B.domRestrict (ker C)) + b ∧
    contact D C + b = contact B C + v ∧ b ≤ v ∧ v ≤ Htrue (L i) j hj := by
  intro B D C v b
  let P := singleRead A i j hj
  have h : ker D = ker B ⊓ ker P := readings_insert A E i j hj
  have hv : v + finrank K (ker D) = finrank K (ker B) := by
    rw [h]; exact restrict_rank_add P (ker B)
  have hb : b + finrank K ↥(ker C ⊓ ker D) = finrank K ↥(ker C ⊓ ker B) := by
    rw [h, ← inf_assoc, inf_comm (ker C) (ker B)]
    exact restrict_rank_add P _
  have bz := B.finrank_range_add_finrank_ker
  have dz := D.finrank_range_add_finrank_ker
  have bk := restrict_rank_add B (ker C)
  have dk := restrict_rank_add D (ker C)
  have bc := (contact_eq B C).1
  have dc := (contact_eq D C).1
  have bv : Nij A E i j hj ≤ Vij A E i j hj := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x.val, x.property.1⟩, rfl⟩
  refine ⟨?_, ?_, ?_, Submodule.finrank_mono bv, Submodule.finrank_le _⟩ <;>
    unfold rk at * <;> omega

theorem read_mul_zero [CharZero K] (P : Parent K n) (a : Op K n j)
    (h : j+2 ≤ n) (Q : Op K n 2) (ha : read P j hj a = 0) :
    read P (j+2) h (mulOp a Q) = 0 := by
  rw [← mem_ker, read_ker, mem_Ann] at ha ⊢
  rw [mulOp_val, mul_comm, act_mul, ha, map_zero]

theorem multiplyLift_readings [CharZero K] (h : j+2 ≤ n) (ok : A.valid j)
    (ok' : A.valid (j+2)) (ρ : RootSide) :
    ∀ u ∈ lift (L i) j hj ρ (Vij A E i j hj), ∀ v ∈ J_i (L i) hn,
      layerMul u v ∈ lift (L i) (j+2) h ρ (Nij A E i (j+2) h) := by
  apply multiplyLift (L i) j hj hn h ρ
  rintro a ⟨x, hx⟩ Q hQ
  obtain ⟨μ, hμ⟩ := A.multQ j h ok ok' Q hQ
  obtain ⟨he, hp⟩ := hμ x.val
  have hb : μ x.val ∈ ker (readings A E (j+2) h) := by
    rw [mem_readings_ker]
    intro t ht
    change read (L t) _ _ (A.e t _ _) = 0
    rw [he]
    exact read_mul_zero j hj (L t) _ h Q ((mem_readings_ker A E j hj x.val).mp x.property t ht)
  have hc : μ x.val ∈ ker (targetRead A (j+2) h) := by
    change A.π (j+2) (μ x.val) ∈ Ann (target K n) (j+2) h
    rw [hp, mem_Ann, mulOp_val, act_mul, (mem_Ann _ hn Q).mp hQ, map_zero]
  refine ⟨⟨μ x.val, hb, hc⟩, ?_⟩
  change read (L i) (j+2) h (A.e i (j+2) (μ x.val)) = _
  rw [he]
  change read (L i) j hj (A.e i j x.val) = read (L i) j hj a at hx
  have hx' := read_mul_zero j hj (L i) (A.e i j x.val - a) h Q (by rw [map_sub, hx, sub_self])
  rwa [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at hx'

theorem empty_readings : ker (readings A ∅ j hj) = ⊤ := by
  ext x
  rw [mem_readings_ker]
  simp

end PermExit1
