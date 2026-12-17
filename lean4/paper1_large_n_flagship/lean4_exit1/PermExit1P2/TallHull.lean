module

public import PermExit1P2.TallGrow

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Quad (scalarPair strictInterior positiveMass)
variable {I : Finset (Word n d)} {J : Space K n d}

def mask (K : Type u) [Field K] (d : ℕ) (U : Flags n) : Layer K n d →ₗ[K] Layer K n d where
  toFun f A := if A.val ⊆ U then f A else 0
  map_add' f g := by funext A;split <;> simp_all
  map_smul' a f := by funext A;split <;> simp_all

def retain (V : Space K n d) (U : Flags n) := V.map (mask K d U)

theorem projectFirst {G : Flags n} (h : G ⊆ U) {A : Word n d} (g : first J G ξ A) :
    first (retain J U) G ξ A := by
  obtain ⟨a,x,hx,nz,e⟩ := g
  refine ⟨a,_,⟨x,hx,rfl⟩,?_,fun B hb y => e B hb ?_⟩
  · simpa only [mask,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left (a.trans h)] using nz
  · exact fun z => y (by change (if B.val ⊆ U then x B else 0) = 0; simp [z])

theorem goodCols {G : Flags n} (h : G ⊆ U) (ξ : Fin n → ℝ) (J : Space K n d) :
    good J G ξ ⊆ inside d U ∧ LinearIndepOn K (col (retain J U)) (↑(good J G ξ) : Set (Word n d)) := by
  have g : ∀ A ∈ good J G ξ, first J G ξ A := fun _ ha => (mem_filter.mp (mem_filter.mp ha).1).2.1
  exact ⟨fun A ha => mem_filter.mpr ⟨mem_univ _,(g A ha).1.trans h⟩,
    headIndep _ G ξ _ fun A ha => projectFirst h (g A ha)⟩

def degrees (U : Flags n) (I : Finset (Word n d)) (i : U) : ℝ :=
  ∑ A ∈ I, if i.val ∈ A.val then 1 else 0

def hullSet (U : Flags n) (J : Space K n d) :=
  degrees U '' {I | I ⊆ inside d U ∧ LinearIndepOn K (col J) (↑I : Set (Word n d))}

def target (J : Space K n d) (U : Flags n) (γ : ℝ) :=
  (fun _ : U => γ*(U.card:ℝ)^(d-1)) ∈ interior (convexHull ℝ (hullSet U J))

theorem pairing (h : I ⊆ inside d U) (ξ : Fin n → ℝ) :
    scalarPair (fun i : U => ξ i) (degrees U I) = ∑ A ∈ I, wt ξ A := by
  simp only [scalarPair,degrees,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro A ha
  have m : A.val ⊆ U := (mem_filter.mp (h ha)).2
  have f : U.filter (fun i => i ∈ A.val) = A.val := by ext i;simp; exact fun u => m u
  rw [← attach_eq_univ, sum_attach U (fun i => if i ∈ A.val then ξ i else 0),← sum_filter,f]
  rfl

theorem interiorByWeight {γ : ℝ} (hg : 0 < γ) (v : ∀ η : Fin n → ℝ, 0 ≤ ∑ i ∈ U, η i → ∑ i ∈ U, max (η i) 0 = (U.card:ℝ) →
    ∃ I ⊆ inside d U, LinearIndepOn K (col J) (↑I : Set (Word n d)) ∧
      γ*(U.card:ℝ)^(d-1)*U.card < ∑ A ∈ I, wt η A) (hu : 0 < (U.card:ℝ)) : target J U γ := by
  have empty : degrees U ∅ ∈ hullSet U J := ⟨∅,⟨empty_subset _,by simp⟩,rfl⟩
  apply strictInterior ((Set.toFinite _).image (degrees U)) ⟨_,empty⟩
  intro ξ hn
  by_cases h : 0 ≤ ∑ i, ξ i
  · let P := ∑ i, max (ξ i) 0
    have hp : 0 < P := positiveMass ξ hn h
    let c := (U.card:ℝ)/P
    have hc : 0 < c := div_pos hu hp
    let η := fun i : Fin n => if hi : i ∈ U then c*ξ ⟨i,hi⟩ else 0
    have hi : ∀ i : U, η i = c*ξ i := fun i => by simp [η,i.property]
    have s : 0 ≤ ∑ i ∈ U, η i := by
      rw [← sum_attach,attach_eq_univ]
      simp_rw [hi,← mul_sum]
      exact mul_nonneg hc.le h
    have z : ∑ i ∈ U, max (η i) 0 = (U.card:ℝ) := by
      rw [← sum_attach,attach_eq_univ]
      have id (i : U) : max (η i) 0 = c*max (ξ i) 0 := by
        rw [hi,mul_max_of_nonneg _ _ hc.le,mul_zero]
      simp_rw [id,← mul_sum]
      exact div_mul_cancel₀ _ hp.ne'
    obtain ⟨I,sub,li,w⟩ := v η s z
    refine ⟨degrees U I,⟨I,⟨sub,li⟩,rfl⟩,?_⟩
    have mul (x : U → ℝ) : c*scalarPair ξ x = scalarPair (fun i : U => η i) x := by
      simp only [scalarPair,hi,mul_sum,mul_assoc]
    apply lt_of_mul_lt_mul_left _ hc.le
    rw [mul,mul,pairing sub]
    have a : ∑ i ∈ U, η i ≤ (U.card:ℝ) :=
      (sum_le_sum fun i _ => le_max_left (η i) 0).trans_eq z
    rw [← sum_attach,attach_eq_univ] at a
    unfold scalarPair
    rw [← sum_mul]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right a (by positivity :
      0 ≤ γ*(U.card:ℝ)^(d-1))).trans_eq (by ring)) w
  refine ⟨_,empty,?_⟩
  simp only [scalarPair,degrees,sum_empty,mul_zero,sum_const_zero,← sum_mul]
  exact mul_neg_of_neg_of_pos (lt_of_not_ge h) (by positivity)

