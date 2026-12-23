import PTen
import PRepeated
/-! A linear map on a prefix of the six products. Its rank is computed
from the kernel on actual polynomials, for ordinary and marked inputs. -/
noncomputable section
namespace Paper1.Interleaved
open Finset Module MvPolynomial PermExit1 LinearMap
universe u
set_option maxHeartbeats 1400000
abbrev Row := Ten × ℤ
def amp (b : Bool) (r : Row) := if b then r.2 else (1 : ℤ)
def visible (b : Bool) (r : Row) : Cells := if amp b r = 0 then ∅ else r.1.cells
def seen (b : Bool) : List Row → Family
  | [] => ∅
  | r :: l => seen b l ∪ T (visible b r)

theorem mem_seen (b : Bool) (l : List Row) (s : Cells) :
    s ∈ seen b l ↔ ∃ r ∈ l, s ∈ T (visible b r) := by
  induction l with
  | nil => simp [seen]
  | cons r l ih => simp [seen,ih,or_comm]

theorem good (b : Bool) (l : List Row) : valid (seen b l) := by
  intro s hs
  obtain ⟨r,_,h⟩ := (mem_seen b l s).mp hs
  obtain ⟨sub,c⟩ := mem_powersetCard.mp h
  refine ⟨c,fun i hi => r.1.bound i ?_⟩
  have x := sub hi
  unfold visible at x
  split at x
  · simp at x
  · exact x

variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] Op K 10 3) (b : Bool)

def tuple (l : List Row) : V →ₗ[K] (Fin l.length → Poly K 10) where
  toFun x i := act ((amp b (l.get i) : K) • (f x).val) (term ((l.get i).1.parent K)).val
  map_add' x y := by funext i; simp [smul_add]
  map_smul' c x := by
    funext i
    simp only [map_smul,Submodule.coe_smul_of_tower,RingHom.id_apply,LinearMap.smul_apply]
    rw [smul_comm,Pi.smul_apply]

variable [CharZero K]
theorem single_zero (x : V) (r : Row) :
    act ((amp b r : K) • (f x).val) (term (r.1.parent K)).val = 0 ↔
      ∀ s ∈ T (visible b r), (f x).val.coeff (word s) = 0 := by
  by_cases h : amp b r = 0
  · have t : T ∅ = ∅ := card_eq_zero.mp ((count _).trans (by decide))
    simp [h,visible,t]
  · rw [map_smul,LinearMap.smul_apply,smul_eq_zero,
      or_iff_right (Int.cast_ne_zero.mpr h),r.1.zero_iff,visible,ite_eq_right h]

theorem same_kernel (l : List Row) :
    ker (tuple f b l) = ker ((readings K (seen b l)).comp f) := by
  ext x
  rw [mem_ker,mem_ker,LinearMap.comp_apply,funext_iff,funext_iff]
  constructor
  · intro h s
    obtain ⟨r,hr,hs⟩ := (mem_seen b l _).mp s.prop
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact (single_zero f b x _).mp (h i) s.val hs
  · intro h i
    apply (single_zero f b x (l.get i)).mpr
    intro s hs
    exact h ⟨s,(mem_seen b l s).mpr ⟨_,List.get_mem l i,hs⟩⟩

variable [FiniteDimensional K V]

theorem tuple_rank (sur : Function.Surjective f) (l : List Row) :
    finrank K (range (tuple f b l)) = (seen b l).card := by
  have e := (tuple f b l).finrank_range_add_finrank_ker
  rw [same_kernel] at e
  have y := ((readings K (seen b l)).comp f).finrank_range_add_finrank_ker
  have onto : Function.Surjective ((readings K (seen b l)).comp f) :=
    (surject (K := K) (good b l)).comp sur
  rw [LinearMap.range_eq_top.mpr onto,
    finrank_top,finrank_pi,Fintype.card_coe] at y
  exact Nat.add_right_cancel (e.trans y.symm)

def changes (prev : List Row) : List Row → List ℕ
  | [] => []
  | r :: l => (finrank K (range (tuple f b (r::prev))) -
      finrank K (range (tuple f b prev))) :: changes (r::prev) l

theorem change_eq (sur : Function.Surjective f) (prev l : List Row) :
    changes f b prev l = increments (seen b prev) (l.map (visible b)) := by
  induction l generalizing prev with
  | nil => rfl
  | cons r l ih =>
    rw [changes,tuple_rank f b sur,tuple_rank f b sur,ih,List.map_cons,increments,seen]
    congr 1
    rw [inc,←card_sdiff_of_subset (subset_union_left (s₁ := seen b prev)
      (s₂ := T (visible b r))),union_sdiff_left]

end Paper1.Interleaved
