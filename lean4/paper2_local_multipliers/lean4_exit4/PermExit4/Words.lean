module
public import PermExit4.AffineHull

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {J K : Type*} [Field K] [Fintype J] [DecidableEq J]
  {B C S : Finset J} {d k : ℕ}

abbrev Words (J K : Type*) := Finset J → K

def z (K : Type*) [Field K] (S : Finset J) : Words J K := Pi.single S 1

def extendWords {G : Type*} [AddCommGroup G] [Module K G] (f : Finset J → G) :
    Words J K →ₗ[K] G where
  toFun x := ∑ S, x S • f S
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' r x := by simp [mul_smul, Finset.smul_sum]

@[simp] theorem extend_z {G : Type*} [AddCommGroup G] [Module K G]
    (f : Finset J → G) (S : Finset J) : extendWords (K := K) f (z K S) = f S := by
  simp [extendWords, z, Pi.single_apply, ite_smul]

theorem reconstruct (x : Words J K) : ∑ S, x S • z K S = x := by
  funext T
  simp [z, Pi.single_apply]

/-- Exclusive cutoff. Degree less than zero means the zero space. -/
def low (J K : Type*) [Field K] (d : ℕ) : Submodule K (Words J K) where
  carrier := {x | ∀ S, d ≤ S.card → x S = 0}
  add_mem' hx hy S hs := by simp [hx S hs, hy S hs]
  zero_mem' S _ := rfl
  smul_mem' r x hx S hs := by simp [hx S hs]

omit [Fintype J] in
theorem low_z (h : S.card < d) : z K S ∈ low J K d := by
  intro T ht
  simp [z, show T ≠ S by rintro rfl; omega]

theorem word_induction {p : Words J K → Prop} (x : Words J K)
    (zero : p 0) (word : ∀ S, x S ≠ 0 → p (z K S))
    (add : ∀ a b, p a → p b → p (a+b)) (smul : ∀ (r : K) a, p a → p (r • a)) :
    p x := by
  rw [← reconstruct x]
  suffices ∀ t : Finset (Finset J), p (∑ S ∈ t, x S • z K S) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa
  | insert a t ha ih =>
    rw [sum_insert ha]
    apply add _ _ _ ih
    by_cases h : x a = 0
    · simpa [h]
    · exact smul _ _ (word _ h)

def pick (j : J) : Module.End K (Words J K) :=
  extendWords fun S => z K (insert j S)

def inc (j : J) : Module.End K (Words J K) :=
  extendWords fun S => if j ∈ S then 0 else z K (insert j S)

def decOp (j : J) : Module.End K (Words J K) :=
  extendWords fun S => if j ∈ S then z K (S.erase j) else 0

def up (B : Finset J) : Module.End K (Words J K) := ∑ j ∈ B, inc j

def down (B : Finset J) : Module.End K (Words J K) := ∑ j ∈ B, decOp j

def level (B : Finset J) (k : ℕ) : Module.End K (Words J K) :=
  extendWords fun S => if (B ∩ S).card = k then z K S else 0

def block (B : Finset J) (c : K) : Module.End K (Words J K) :=
  (∑ j ∈ B, pick j) - c • LinearMap.id

@[simp] theorem pick_z (j : J) (S : Finset J) : pick j (z K S) = z K (insert j S) :=
  extend_z _ _

@[simp] theorem level_z (B : Finset J) (k : ℕ) (S : Finset J) : level B k (z K S) =
    if (B ∩ S).card = k then z K S else 0 := extend_z _ _

theorem level_apply (B : Finset J) (k : ℕ) (x : Words J K) (S : Finset J) :
    level B k x S = if (B ∩ S).card = k then x S else 0 := by
  simp [level, extendWords, z, Pi.single_apply, ite_apply, smul_ite,
    ← ite_and, and_comm]
  rw [sum_eq_single S] <;> simp +contextual [eq_comm]

theorem pick_low (j : J) {x : Words J K} (hx : x ∈ low J K d) :
    pick j x ∈ low J K (d+1) := by
  rw [← reconstruct x, map_sum]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases h : d ≤ S.card
  · simp [hx S h]
  rw [map_smul, pick_z]
  exact Submodule.smul_mem _ _ (low_z (by have := card_insert_le j S; omega))

theorem inc_low (j : J) {x : Words J K} (hx : x ∈ low J K d) :
    inc j x ∈ low J K (d+1) := by
  rw [← reconstruct x, map_sum]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases h : d ≤ S.card
  · simp [hx S h]
  rw [map_smul, inc, extend_z]
  split
  · simp
  exact Submodule.smul_mem _ _ (low_z (by have := card_insert_le j S; omega))

theorem down_low (B : Finset J) {x : Words J K} (hx : x ∈ low J K d) :
    down B x ∈ low J K (d-1) := by
  rw [down, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← reconstruct x, map_sum]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases h : d ≤ S.card
  · simp [hx S h]
  rw [map_smul, decOp, extend_z]
  split
  · rename_i hj
    have hp := Finset.card_pos.mpr ⟨j,hj⟩
    have he : (S.erase j).card < d-1 := by rw [card_erase_of_mem hj]; omega
    exact Submodule.smul_mem _ _ (low_z he)
  · simp

theorem pick_comm (i j : J) (x : Words J K) : pick i (pick j x) = pick j (pick i x) := by
  induction x using word_induction with
  | word S _ => simp [insert_comm i j]
  | _ => simp_all

/-- Incidence evaluation on the Boolean cube. -/
def evaluateCube : Words J K →ₗ[K] Words J K :=
  extendWords (fun S T => if S ⊆ T then 1 else 0)

theorem eval_cube_injective : Function.Injective (evaluateCube (J := J) (K := K)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  funext T
  change x T = 0
  induction T using Finset.strongInductionOn
  case _ T ih =>
    have e := congrFun hx T
    change (∑ S : Finset J, x S • (fun U : Finset J => if S ⊆ U then (1 : K) else 0)) T = 0 at e
    rw [Finset.sum_apply] at e
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [sum_eq_single T] at e
    · simpa using e
    · intro S _ hn
      by_cases h : S ⊆ T
      · rw [ih S (Finset.ssubset_iff_subset_ne.mpr ⟨h, hn⟩), zero_mul]
      · simp [h]
    · simp

end PermExit4

