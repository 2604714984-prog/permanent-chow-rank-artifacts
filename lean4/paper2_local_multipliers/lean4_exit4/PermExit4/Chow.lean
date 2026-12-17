module
public import PermExit4.Coordinates
public import Mathlib.Algebra.MvPolynomial.Basic
public import PermExit4.OpenSetBarrier
public import PermExit4.Degree

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K σ : Type*} [Field K] [Fintype σ] {n m : ℕ}
open MvPolynomial

abbrev Slots (K σ : Type*) (n : ℕ) := Fin n → σ → K

def form : (σ → K) →ₗ[K] MvPolynomial σ K where
  toFun a := ∑ i, a i • X i
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum,smul_smul]

def ordinary (y : Slots K σ n) := ∏ j, form (y j)

def weighted (y : Kˣ × Slots K σ n) := (y.1 : K) • ordinary y.2

def slotRing (K σ : Type*) [Field K] (n : ℕ) :=
  powerRing (powerRing (line K) σ) (Fin n)

def weightRing (K σ : Type*) [Field K] (n : ℕ) :=
  productRing (laurent K) (slotRing K σ n)

def word (K : Type*) [Field K] (w : Fin n → σ) : MvPolynomial σ K := ∏ i, X (w i)

theorem expand_ordinary (y : Slots K σ n) :
    ordinary y = ∑ w : Fin n → σ, (∏ i, y i (w i)) • word K w := by
  unfold ordinary
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk, Fintype.prod_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [word,Algebra.smul_def,prod_mul_distrib,map_prod]

theorem reg_prod {X I : Type*} {R : Subalgebra K (X → K)}
    {f : I → X → K} (s : Finset I) (h : ∀ i ∈ s, f i ∈ R) :
    (fun x => ∏ i ∈ s, f i x) ∈ R := by
  convert R.prod_mem (t := s) (f := f) h using 1
  funext x; simp

theorem ordinary_regular : Regular (slotRing K σ n) ordinary := by
  conv => arg 2; ext y; rw [expand_ordinary]
  refine regular_sum _ (f := fun (w : Fin n → σ) (y : Slots K σ n) => (∏ i, y i (w i)) • word K w) (fun w _ => ?_)
  exact Regular.smul (reg_prod _ (f := fun i (y : Slots K σ n) => y i (w i))
    fun i _ => power_coord (power_coord line_coord (w i)) i) (regular_const _)

theorem weighted_regular : Regular (weightRing K σ n) weighted := by
  have hv : Regular (weightRing K σ n) (fun y => ordinary y.2) :=
    fun l => ⟨fun y => (laurent K).algebraMap_mem (l (ordinary y)),fun _ => ordinary_regular l⟩
  exact Regular.smul (R := weightRing K σ n) (g := fun y => (y.1 : K)) ⟨fun _ => unit_coord,
    fun x => (slotRing K σ n).algebraMap_mem x.val⟩ hv

theorem slot_domain [CharZero K] : NoZeroDivisors (slotRing K σ n) := by
  have := line_domain (K := K)
  have := power_domain (line K) σ
  exact power_domain _ _

theorem weight_domain [CharZero K] : NoZeroDivisors (weightRing K σ n) := by
  have := laurent_domain (K := K)
  have := slot_domain (K := K) (σ := σ) (n := n)
  exact product_domain _ _

theorem finite_expansion {Y V I : Type*} [Fintype I] [AddCommGroup V] [Module K V]
    (φ : Y → V) (v : I → V) (h : ∀ y, ∃ w : I → K, φ y = ∑ i, w i • v i) :
    Module.Finite K (hull K φ) := by
  let T := insert ((1 : K),(0 : V)) (Set.range (fun i => ((0 : K),v i)))
  have : Module.Finite K (Submodule.span K T) :=
    Module.Finite.span_of_finite _ ((Set.finite_range _).insert _)
  have hl : hull K φ ≤ Submodule.span K T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    obtain ⟨w,hw⟩ := h y
    have e : liftPoint K φ y = ((1 : K), (0 : V)) + ∑ i, w i • ((0 : K), v i) := by
      ext <;> simp [liftPoint, hw, Prod.fst_sum, Prod.snd_sum]
    rw [e]
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))))
  exact Module.Finite.of_injective _ (Submodule.inclusion_injective hl)

theorem ordinary_finite : Module.Finite K (hull K (ordinary (K := K) (σ := σ) (n := n))) :=
  finite_expansion _ (word K (n := n) (σ := σ)) fun y => ⟨_,expand_ordinary y⟩

theorem weighted_finite : Module.Finite K (hull K (weighted (K := K) (σ := σ) (n := n))) := by
  apply finite_expansion _ (word K (n := n) (σ := σ))
  intro y
  refine ⟨fun w => (y.1 : K) * ∏ i, y.2 i (w i),?_⟩
  simp [weighted,expand_ordinary,Finset.smul_sum,mul_smul]

def linearForms (K σ : Type*) [Field K] [Fintype σ] :=
  (LinearMap.range (form (K := K) (σ := σ))).toAddSubgroup

theorem image_products : Set.range (ordinary (K := K) (σ := σ) (n := n)) =
    products (linearForms K σ) n := by
  induction n with
  | zero => ext; simp [products,ordinary]; exact _root_.eq_comm
  | succ n ih =>
    ext p
    constructor
    · rintro ⟨y,rfl⟩
      rw [ordinary, Fin.prod_univ_succ]
      exact prod_cons (show form (y 0) ∈ linearForms K σ from ⟨_,rfl⟩)
        (ih ▸ (show ordinary (fun i : Fin n => y i.succ) ∈ Set.range ordinary from
          Set.mem_range_self _))
    · intro h
      obtain ⟨a,⟨v,rfl⟩,b,hb,rfl⟩ := prod_step h
      rw [← ih] at hb
      obtain ⟨y,rfl⟩ := hb
      exact ⟨Fin.cons (α := fun _ => σ → K) v y, by simp [ordinary,Fin.prod_univ_succ]⟩

theorem word_product (w : Fin n → σ) : word K w ∈ products (linearForms K σ) n := by
  classical
  rw [← image_products]
  refine ⟨fun i => Pi.single (w i) 1,?_⟩
  simp [ordinary,word,form,Pi.single_apply,ite_smul]

def permanent (K : Type*) [Field K] (n : ℕ) :=
  ∑ e : Equiv.Perm (Fin n), word K fun i => (e i,i)

theorem permanent_generated (K : Type*) [Field K] (n : ℕ) :
    permanent K n ∈ AddSubmonoid.closure (products (linearForms K (Fin n × Fin n)) n) :=
  AddSubmonoid.sum_mem _ fun _ _ => AddSubmonoid.subset_closure (word_product _)

end PermExit4

