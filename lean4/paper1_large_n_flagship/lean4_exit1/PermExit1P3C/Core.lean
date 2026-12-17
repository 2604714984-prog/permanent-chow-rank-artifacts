module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace PermExit1P3C

open scoped BigOperators
open MvPolynomial

universe u v

/-! ### SharedCore (unweighted & shared declarations only) -/

/-- A board cell in an `n × n` matrix. -/
abbrev Cell (n : ℕ) : Type := Fin n × Fin n

/-- Monomial multi-index on `n × n` board cells. -/
abbrev Idx (n : ℕ) : Type := Cell n →₀ ℕ

/-- Multivariate polynomial ring over a field `K` in `n × n` cell variables. -/
abbrev Poly (K : Type u) [Field K] (n : ℕ) : Type u := MvPolynomial (Cell n) K

/-- Homogeneous polynomials of degree `j` in `n × n` variables. -/
abbrev Hom (K : Type u) [Field K] (n : ℕ) (j : ℕ) : Type u :=
  ↥(MvPolynomial.homogeneousSubmodule (Cell n) K j)

/-- A parent specified by `n` linear forms on the `n × n` board. -/
abbrev Parent (K : Type u) [Field K] (n : ℕ) : Type u := Fin n → Cell n → K

/-- Binomial layer dimension `C(n, j)`. -/
def Cbin (n j : ℕ) : ℕ := Nat.choose n j

/-- Glynn upper-bound target length `G(n) = 2^(n - 1)`. -/
def G (n : ℕ) : ℕ := 2 ^ (Nat.pred n)

/-- The two arms of the unweighted first-derivative cover branch. -/
inductive ArmT : Type
  | ordArm
  | tagArm
  deriving DecidableEq, Repr

instance instFintypeArmT : Fintype ArmT where
  elems := {.ordArm, .tagArm}
  complete := by
    intro a
    cases a <;> simp

/-- Swap between the ordinary arm and the marked arm. -/
def ArmT.other : ArmT → ArmT
  | .ordArm => .tagArm
  | .tagArm => .ordArm

theorem ArmT.other_other (α : ArmT) : α.other.other = α := by
  cases α <;> rfl

theorem ArmT.sum_eq {M : Type*} [AddCommMonoid M] (f : ArmT → M) :
    ∑ α : ArmT, f α = f .ordArm + f .tagArm := by
  change ∑ α ∈ ({ArmT.ordArm, ArmT.tagArm} : Finset ArmT), f α = f .ordArm + f .tagArm
  simp

/-- Total enumeration of a finite parent index type `ι`. -/
structure IndexOrder (ι : Type v) [Fintype ι] : Type v where
  m : ℕ
  enum : Fin m ≃ ι

/-- The strict prefix of elements appearing before position `t` in `e`. -/
noncomputable def IndexOrder.before {ι : Type v} [Fintype ι] (e : IndexOrder ι) (t : Fin e.m) :
    Finset ι := by
  classical
  exact (Finset.univ.filter (fun a : Fin e.m => a < t)).image e.enum

/-- The induced sublist of elements of `E` in the order `e`. -/
noncomputable def IndexOrder.inducedList {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : IndexOrder ι) (E : Finset ι) : List ι :=
  ((List.finRange e.m).map e.enum).filter (fun i => decide (i ∈ E))

theorem IndexOrder.card_eq {ι : Type v} [Fintype ι] (e : IndexOrder ι) :
    e.m = Fintype.card ι := by
  simpa using Fintype.card_congr e.enum

theorem IndexOrder.mem_before_iff {ι : Type v} [Fintype ι] (e : IndexOrder ι) (t : Fin e.m)
    (i : ι) : i ∈ e.before t ↔ e.enum.symm i < t := by
  classical
  unfold IndexOrder.before
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨e.enum.symm i, h, e.enum.apply_symm_apply i⟩

theorem IndexOrder.not_mem_before {ι : Type v} [Fintype ι] (e : IndexOrder ι) (t : Fin e.m) :
    e.enum t ∉ e.before t := by
  rw [IndexOrder.mem_before_iff]
  simp

theorem IndexOrder.inducedList_nodup {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : IndexOrder ι) (E : Finset ι) : (e.inducedList E).Nodup := by
  unfold IndexOrder.inducedList
  exact ((List.nodup_finRange e.m).map e.enum.injective).filter _

theorem IndexOrder.mem_inducedList {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : IndexOrder ι) (E : Finset ι) (i : ι) :
    i ∈ e.inducedList E ↔ i ∈ E := by
  unfold IndexOrder.inducedList
  simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hi⟩; exact hi
  · intro hi
    exact ⟨⟨e.enum.symm i, e.enum.apply_symm_apply i⟩, hi⟩

theorem IndexOrder.inducedList_toFinset {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : IndexOrder ι) (E : Finset ι) : (e.inducedList E).toFinset = E := by
  ext i
  simp [IndexOrder.mem_inducedList]

/-! ### Differential operator copy `Op K n j` and finite dimensionality -/

/-- Differential-operator copy of degree-`j` homogeneous polynomials. -/
structure Op (K : Type u) [Field K] (n : ℕ) (j : ℕ) : Type u where
  val : Hom K n j

@[ext]
theorem Op.ext {K : Type u} [Field K] {n j : ℕ} {a b : Op K n j} (h : a.val = b.val) :
    a = b := by
  cases a; cases b; congr

noncomputable instance instZeroOp (K : Type u) [Field K] (n j : ℕ) : Zero (Op K n j) := ⟨⟨0⟩⟩
noncomputable instance instAddOp (K : Type u) [Field K] (n j : ℕ) : Add (Op K n j) :=
  ⟨fun a b => ⟨a.val + b.val⟩⟩
noncomputable instance instNegOp (K : Type u) [Field K] (n j : ℕ) : Neg (Op K n j) :=
  ⟨fun a => ⟨-a.val⟩⟩
noncomputable instance instSubOp (K : Type u) [Field K] (n j : ℕ) : Sub (Op K n j) :=
  ⟨fun a b => ⟨a.val - b.val⟩⟩
noncomputable instance instNSMulOp (K : Type u) [Field K] (n j : ℕ) : SMul ℕ (Op K n j) :=
  ⟨fun k a => ⟨k • a.val⟩⟩
noncomputable instance instZSMulOp (K : Type u) [Field K] (n j : ℕ) : SMul ℤ (Op K n j) :=
  ⟨fun k a => ⟨k • a.val⟩⟩
noncomputable instance instSMulOp (K : Type u) [Field K] (n j : ℕ) : SMul K (Op K n j) :=
  ⟨fun c a => ⟨c • a.val⟩⟩

@[simp] theorem Op.val_zero {K : Type u} [Field K] {n j : ℕ} :
    (0 : Op K n j).val = 0 := rfl
@[simp] theorem Op.val_add {K : Type u} [Field K] {n j : ℕ} (a b : Op K n j) :
    (a + b).val = a.val + b.val := rfl
@[simp] theorem Op.val_neg {K : Type u} [Field K] {n j : ℕ} (a : Op K n j) :
    (-a).val = -a.val := rfl
@[simp] theorem Op.val_sub {K : Type u} [Field K] {n j : ℕ} (a b : Op K n j) :
    (a - b).val = a.val - b.val := rfl
@[simp] theorem Op.val_smul {K : Type u} [Field K] {n j : ℕ} (c : K) (a : Op K n j) :
    (c • a).val = c • a.val := rfl

noncomputable instance instAddCommGroupOp (K : Type u) [Field K] (n j : ℕ) :
    AddCommGroup (Op K n j) where
  add_assoc a b c := Op.ext (add_assoc a.val b.val c.val)
  zero_add a := Op.ext (zero_add a.val)
  add_zero a := Op.ext (add_zero a.val)
  nsmul := (· • ·)
  nsmul_zero a := Op.ext (zero_smul ℕ a.val)
  nsmul_succ k a := Op.ext (succ_nsmul a.val k)
  zsmul := (· • ·)
  zsmul_zero' a := Op.ext (zero_smul ℤ a.val)
  zsmul_succ' k a := Op.ext (by
    change ((Int.ofNat k.succ) • a.val) = (Int.ofNat k) • a.val + a.val
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' k a := Op.ext (by
    change (Int.negSucc k • a.val) = -((Int.ofNat k.succ) • a.val)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  sub_eq_add_neg a b := Op.ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := Op.ext (neg_add_cancel a.val)
  add_comm a b := Op.ext (add_comm a.val b.val)

noncomputable instance instModuleOp (K : Type u) [Field K] (n j : ℕ) :
    Module K (Op K n j) where
  one_smul a := Op.ext (one_smul K a.val)
  mul_smul c d a := Op.ext (mul_smul c d a.val)
  smul_zero c := Op.ext (smul_zero c)
  smul_add c a b := Op.ext (smul_add c a.val b.val)
  add_smul c d a := Op.ext (add_smul c d a.val)
  zero_smul a := Op.ext (zero_smul K a.val)

/-- Canonical `K`-linear equivalence between `Op K n j` and `Hom K n j`. -/
noncomputable def opToHom (K : Type u) [Field K] (n j : ℕ) : Op K n j ≃ₗ[K] Hom K n j where
  toFun := Op.val
  invFun := Op.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem Op.val_finset_sum {K : Type u} [Field K] {n j : ℕ} {α : Type*}
    (s : Finset α) (f : α → Op K n j) :
    (∑ x ∈ s, f x).val = ∑ x ∈ s, (f x).val :=
  map_sum (opToHom K n j) f s

/-- Explicit transport of `Op K n j` along a degree equality `h : j = k`. -/
noncomputable def opTransport {K : Type u} [Field K] {n j k : ℕ} (h : j = k) :
    Op K n j ≃ₗ[K] Op K n k where
  toFun a := h ▸ a
  invFun b := h.symm ▸ b
  map_add' a b := by subst h; rfl
  map_smul' c a := by subst h; rfl
  left_inv a := by subst h; rfl
  right_inv b := by subst h; rfl

theorem opTransport_val {K : Type u} [Field K] {n j k : ℕ} (h : j = k) (a : Op K n j) :
    (opTransport h a).val.1 = a.val.1 := by
  subst h; rfl

/-- Total degree of a multi-index, aligned with `MvPolynomial.IsHomogeneous`. -/
noncomputable def idxDeg {n : ℕ} (α : Idx n) : ℕ :=
  Finsupp.weight (1 : Cell n → ℕ) α

theorem idxDeg_eq_sum {n : ℕ} (α : Idx n) : idxDeg α = ∑ g : Cell n, α g := by
  simp [idxDeg, Finsupp.weight_apply, Finsupp.sum_fintype]

theorem idxDeg_zero (n : ℕ) : idxDeg (0 : Idx n) = 0 := by
  simp [idxDeg_eq_sum]

theorem idxDeg_single {n : ℕ} (g : Cell n) (k : ℕ) : idxDeg (Finsupp.single g k) = k := by
  classical
  rw [idxDeg_eq_sum, Finset.sum_eq_single g]
  · simp
  · intro h _ hne; exact Finsupp.single_eq_of_ne hne
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem idxDeg_add {n : ℕ} (α β : Idx n) : idxDeg (α + β) = idxDeg α + idxDeg β := by
  simp [idxDeg_eq_sum, Finset.sum_add_distrib]

theorem idxDeg_tsub {n : ℕ} {α β : Idx n} (h : α ≤ β) :
    idxDeg (β - α) = idxDeg β - idxDeg α := by
  have hadd : (β - α) + α = β := tsub_add_cancel_of_le h
  have hd := congrArg idxDeg hadd
  rw [idxDeg_add] at hd
  omega

theorem idxDeg_le_of_le {n : ℕ} {α β : Idx n} (h : α ≤ β) : idxDeg α ≤ idxDeg β := by
  rw [idxDeg_eq_sum, idxDeg_eq_sum]
  exact Finset.sum_le_sum (fun g _ => h g)

theorem isHomogeneous_monomial_of_deg {K : Type u} [Field K] {n j : ℕ}
    (α : Idx n) (c : K) (h : idxDeg α = j) :
    (MvPolynomial.monomial α c).IsHomogeneous j := by
  intro β hβ
  rw [MvPolynomial.coeff_monomial] at hβ
  split_ifs at hβ with hEq
  · exact hEq ▸ h
  · exact (hβ rfl).elim

/-- The finite set of multi-indices of total degree `j`. -/
noncomputable def idxOfDeg (n j : ℕ) : Finset (Idx n) := by
  classical
  exact ((Finset.univ : Finset (Cell n → Fin (j + 1))).image
    (fun f => Finsupp.equivFunOnFinite.symm (fun g => (f g).val))).filter
    (fun α => idxDeg α = j)

theorem mem_idxOfDeg {n j : ℕ} (α : Idx n) : α ∈ idxOfDeg n j ↔ idxDeg α = j := by
  classical
  simp only [idxOfDeg, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro hdeg
    refine ⟨?_, hdeg⟩
    have hle : ∀ g : Cell n, α g ≤ j := by
      intro g
      rw [← hdeg, idxDeg_eq_sum]
      exact Finset.single_le_sum (f := fun x => α x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
    refine ⟨fun g => ⟨α g, Nat.lt_succ_of_le (hle g)⟩, ?_⟩
    ext g
    simp

/-- Degree-`j` monomial as an element of `Hom K n j`. -/
noncomputable def homMonomial (K : Type u) [Field K] {n j : ℕ} (α : Idx n)
    (h : idxDeg α = j) : Hom K n j :=
  ⟨MvPolynomial.monomial α 1,
    (MvPolynomial.mem_homogeneousSubmodule j _).mpr (isHomogeneous_monomial_of_deg α 1 h)⟩

/-- Degree-`j` monomial as an element of `Op K n j`. -/
noncomputable def opMonomial (K : Type u) [Field K] {n j : ℕ} (α : Idx n)
    (h : idxDeg α = j) : Op K n j :=
  ⟨homMonomial K α h⟩

instance instModuleFiniteHom (K : Type u) [Field K] (n j : ℕ) :
    Module.Finite K (Hom K n j) := by
  classical
  let φ : (↥(idxOfDeg n j) → K) →ₗ[K] Hom K n j :=
    { toFun := fun c => ∑ α : ↥(idxOfDeg n j),
        c α • homMonomial K α.1 ((mem_idxOfDeg α.1).mp α.2)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  refine Module.Finite.of_surjective φ ?_
  intro p
  refine ⟨fun α => p.1.coeff α.1, ?_⟩
  apply Subtype.ext
  have hp : p.1.IsHomogeneous j := (MvPolynomial.mem_homogeneousSubmodule j p.1).mp p.2
  change (∑ α : ↥(idxOfDeg n j), p.1.coeff α.1 • homMonomial K α.1 ((mem_idxOfDeg α.1).mp α.2)).1 = p.1
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower, homMonomial]
  conv_rhs => rw [p.1.as_sum]
  symm
  rw [Finset.sum_coe_sort (idxOfDeg n j)
    (fun α => p.1.coeff α • MvPolynomial.monomial α (1 : K))]
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro α hα
    rw [mem_idxOfDeg]
    exact hp (MvPolynomial.mem_support_iff.mp hα)
  · intro α hα
    have hnot : α ∉ p.1.support := (Finset.mem_sdiff.mp hα).2
    have hzero : p.1.coeff α = 0 := by
      simpa [MvPolynomial.mem_support_iff] using hnot
    simp [hzero]
  · intro α _
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

instance instModuleFiniteOp (K : Type u) [Field K] (n j : ℕ) :
    Module.Finite K (Op K n j) :=
  Module.Finite.equiv (opToHom K n j).symm

/-- Constant operator `1` in `Op K n 0`. -/
noncomputable def opOne (K : Type u) [Field K] (n : ℕ) : Op K n 0 :=
  opMonomial K (0 : Idx n) (idxDeg_zero n)

/-- First-order coordinate operator `∂_g` in `Op K n 1`. -/
noncomputable def opX (K : Type u) [Field K] (n : ℕ) (g : Cell n) : Op K n 1 :=
  opMonomial K (Finsupp.single g 1) (idxDeg_single g 1)

theorem opOne_val (K : Type u) [Field K] (n : ℕ) :
    (opOne K n).val.1 = (1 : Poly K n) := by
  change MvPolynomial.monomial 0 (1 : K) = 1
  rw [← MvPolynomial.C_apply, map_one]

theorem opX_val (K : Type u) [Field K] (n : ℕ) (g : Cell n) :
    (opX K n g).val.1 = MvPolynomial.X g := by
  simp [opX, opMonomial, homMonomial, MvPolynomial.X]

/-- Graded multiplication of differential operators `Op K n j × Op K n k → Op K n (j + k)`. -/
noncomputable def mulOp (K : Type u) [Field K] (n j k : ℕ) :
    Op K n j →ₗ[K] Op K n k →ₗ[K] Op K n (j + k) :=
  LinearMap.mk₂ K
    (fun a b => ⟨⟨a.val.1 * b.val.1, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact ((MvPolynomial.mem_homogeneousSubmodule j a.val.1).mp a.val.2).mul
        ((MvPolynomial.mem_homogeneousSubmodule k b.val.1).mp b.val.2)⟩⟩)
    (fun a₁ a₂ b => by apply Op.ext; apply Subtype.ext; exact add_mul a₁.val.1 a₂.val.1 b.val.1)
    (fun c a b => by apply Op.ext; apply Subtype.ext; exact smul_mul_assoc c a.val.1 b.val.1)
    (fun a b₁ b₂ => by apply Op.ext; apply Subtype.ext; exact mul_add a.val.1 b₁.val.1 b₂.val.1)
    (fun c a b => by apply Op.ext; apply Subtype.ext; exact mul_smul_comm c a.val.1 b.val.1)

theorem mulOp_val {K : Type u} [Field K] {n j k : ℕ} (a : Op K n j) (b : Op K n k) :
    (mulOp K n j k a b).val.1 = a.val.1 * b.val.1 := rfl

/-! ### Linear forms, products `term`, permanent `target`, and `nonzeroProduct` -/

/-- Linear form on `n × n` cells with coefficients `c`. -/
noncomputable def linearForm (K : Type u) [Field K] (n : ℕ) (c : Cell n → K) : Poly K n :=
  ∑ g : Cell n, MvPolynomial.C (c g) * MvPolynomial.X g

theorem linearForm_isHomogeneous (K : Type u) [Field K] (n : ℕ) (c : Cell n → K) :
    (linearForm K n c).IsHomogeneous 1 := by
  unfold linearForm
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun g _ => ?_)
  simpa using (MvPolynomial.isHomogeneous_C (Cell n) (c g)).mul (MvPolynomial.isHomogeneous_X K g)

theorem coeff_linearForm (K : Type u) [Field K] (n : ℕ) (c : Cell n → K) (g : Cell n) :
    (linearForm K n c).coeff (Finsupp.single g 1) = c g := by
  classical
  unfold linearForm
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single g]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    simp
  · intro h _ hne
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    have : Finsupp.single h 1 ≠ Finsupp.single g 1 := by
      intro heq
      exact hne (Finsupp.single_left_injective (Nat.one_ne_zero) heq)
    simp [this]
  · intro h
    exact (h (Finset.mem_univ g)).elim

/-- Linear equivalence `(Cell n → K) ≃ₗ[K] Hom K n 1`. -/
noncomputable def linear (K : Type u) [Field K] (n : ℕ) : (Cell n → K) ≃ₗ[K] Hom K n 1 where
  toFun c := ⟨linearForm K n c, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
    (linearForm_isHomogeneous K n c)⟩
  invFun p g := p.1.coeff (Finsupp.single g 1)
  map_add' c₁ c₂ := by
    apply Subtype.ext
    simp [linearForm, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    apply Subtype.ext
    simp [linearForm, Finset.mul_sum, MvPolynomial.smul_eq_C_mul, mul_assoc]
  left_inv c := by
    ext g
    exact coeff_linearForm K n c g
  right_inv p := by
    classical
    apply Subtype.ext
    have hp : p.1.IsHomogeneous 1 := (MvPolynomial.mem_homogeneousSubmodule 1 p.1).mp p.2
    ext α
    by_cases hdeg : idxDeg α = 1
    · have hex : ∃ g : Cell n, α = Finsupp.single g 1 := by
        have hex_pos : ∃ g : Cell n, 0 < α g := by
          by_contra hno
          push Not at hno
          have h0 : idxDeg α = 0 := by
            rw [idxDeg_eq_sum]
            exact Finset.sum_eq_zero (fun g _ => Nat.le_zero.mp (hno g))
          omega
        obtain ⟨g, hg⟩ := hex_pos
        have hle : α g ≤ 1 := by
          rw [← hdeg, idxDeg_eq_sum]
          exact Finset.single_le_sum (f := fun x => α x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
        have hval : α g = 1 := le_antisymm hle hg
        refine ⟨g, ?_⟩
        ext h
        by_cases hh : h = g
        · subst hh; simp [hval]
        · rw [Finsupp.single_eq_of_ne hh]
          by_contra hnz
          have hpair : α g + α h ≤ idxDeg α := by
            rw [idxDeg_eq_sum]
            have hsub : ({g, h} : Finset (Cell n)) ⊆ Finset.univ := Finset.subset_univ _
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => α x) hsub
              (fun _ _ _ => Nat.zero_le _)
            rwa [Finset.sum_pair (Ne.symm hh)] at this
          omega
      rcases hex with ⟨g, rfl⟩
      exact coeff_linearForm K n (fun h => p.1.coeff (Finsupp.single h 1)) g
    · have h1 : (linearForm K n (fun h => p.1.coeff (Finsupp.single h 1))).coeff α = 0 := by
        by_contra hnz
        exact hdeg (linearForm_isHomogeneous K n _ hnz)
      have h2 : p.1.coeff α = 0 := by
        by_contra hnz
        exact hdeg (hp hnz)
      rw [h1, h2]

/-- The degree-`n` polynomial product of a parent's `n` linear forms. -/
noncomputable def termPoly (K : Type u) [Field K] (n : ℕ) (L : Parent K n) : Poly K n :=
  ∏ t : Fin n, linearForm K n (L t)

theorem termPoly_isHomogeneous (K : Type u) [Field K] (n : ℕ) (L : Parent K n) :
    (termPoly K n L).IsHomogeneous n := by
  unfold termPoly
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun t : Fin n => linearForm K n (L t)) (fun _ => 1)
    (fun t _ => linearForm_isHomogeneous K n (L t))

/-- The homogeneous degree-`n` product `term L ∈ Hom K n n`. -/
noncomputable def term (K : Type u) [Field K] (n : ℕ) (L : Parent K n) : Hom K n n :=
  ⟨termPoly K n L, (MvPolynomial.mem_homogeneousSubmodule n _).mpr (termPoly_isHomogeneous K n L)⟩

theorem nonzeroProduct (K : Type u) [Field K] (n : ℕ) (L : Parent K n) :
    term K n L ≠ 0 ↔ ∀ t : Fin n, L t ≠ 0 := by
  have hzero : term K n L = 0 ↔ termPoly K n L = 0 := by
    constructor
    · intro h; exact congrArg Subtype.val h
    · intro h; exact Subtype.ext h
  rw [ne_eq, hzero, termPoly, Finset.prod_eq_zero_iff]
  push Not
  constructor
  · intro h t hLt
    have hf : linearForm K n (L t) = 0 := by simp [linearForm, hLt]
    exact h t (Finset.mem_univ t) hf
  · intro h t _ hzeroForm
    apply h t
    ext g
    have := congrArg (fun q : Poly K n => q.coeff (Finsupp.single g 1)) hzeroForm
    rw [coeff_linearForm] at this
    simpa using this

/-- The permanent polynomial `perm_n`. -/
noncomputable def targetPoly (K : Type u) [Field K] (n : ℕ) : Poly K n :=
  ∑ σ : Equiv.Perm (Fin n), ∏ a : Fin n, MvPolynomial.X (a, σ a)

theorem targetPoly_isHomogeneous (K : Type u) [Field K] (n : ℕ) :
    (targetPoly K n).IsHomogeneous n := by
  unfold targetPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun σ _ => ?_)
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun a : Fin n => (MvPolynomial.X (a, σ a) : Poly K n)) (fun _ => 1)
    (fun a _ => MvPolynomial.isHomogeneous_X K (a, σ a))

/-- The permanent `target K n ∈ Hom K n n`. -/
noncomputable def target (K : Type u) [Field K] (n : ℕ) : Hom K n n :=
  ⟨targetPoly K n, (MvPolynomial.mem_homogeneousSubmodule n _).mpr (targetPoly_isHomogeneous K n)⟩

theorem finsupp_finset_sum_apply {α β : Type*} {M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- Multi-index of the graph of a permutation `σ`. -/
noncomputable def permIdx {n : ℕ} (σ : Equiv.Perm (Fin n)) : Idx n :=
  ∑ a : Fin n, Finsupp.single (a, σ a) 1

theorem permIdx_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : Cell n) :
    permIdx σ g = if g.2 = σ g.1 then 1 else 0 := by
  classical
  unfold permIdx
  rw [finsupp_finset_sum_apply]
  by_cases h : g.2 = σ g.1
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single g.1]
    · have hg : (g.1, σ g.1) = g := Prod.ext rfl h.symm
      rw [hg, Finsupp.single_eq_same]
    · intro a _ ha
      have hne : g ≠ (a, σ a) := fun heq => ha (congrArg Prod.fst heq.symm)
      exact Finsupp.single_eq_of_ne hne
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    have hne : g ≠ (a, σ a) := by
      intro heq
      have h1 : g.1 = a := congrArg Prod.fst heq
      have h2 : g.2 = σ a := congrArg Prod.snd heq
      rw [← h1] at h2
      exact h h2
    exact Finsupp.single_eq_of_ne hne

theorem permIdx_injective {n : ℕ} : Function.Injective (@permIdx n) := by
  intro σ τ h
  ext a
  have h1 := congrArg (fun f : Idx n => f (a, σ a)) h
  rw [permIdx_apply, permIdx_apply] at h1
  simp only [↓reduceIte] at h1
  have hEq : σ a = τ a := by
    by_contra hne
    simp [hne] at h1
  exact congrArg Fin.val hEq

theorem prod_X_perm (K : Type u) [Field K] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (∏ a : Fin n, (MvPolynomial.X (a, σ a) : Poly K n)) = MvPolynomial.monomial (permIdx σ) 1 := by
  classical
  unfold permIdx
  have h : ∀ s : Finset (Fin n),
      (∏ a ∈ s, (MvPolynomial.X (a, σ a) : Poly K n)) =
        MvPolynomial.monomial (∑ a ∈ s, Finsupp.single (a, σ a) 1) 1 := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.prod_empty, Finset.sum_empty]
      rw [← MvPolynomial.C_apply, map_one]
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one]
  exact h Finset.univ

theorem coeff_target_perm (K : Type u) [Field K] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (target K n).1.coeff (permIdx σ) = 1 := by
  classical
  change (targetPoly K n).coeff (permIdx σ) = 1
  unfold targetPoly
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single σ]
  · rw [prod_X_perm, MvPolynomial.coeff_monomial]
    simp
  · intro τ _ hne
    rw [prod_X_perm, MvPolynomial.coeff_monomial]
    have hne' : permIdx τ ≠ permIdx σ := fun h => hne (permIdx_injective h)
    simp [hne']
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem target_ne_zero (K : Type u) [Field K] (n : ℕ) : target K n ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : Hom K n n => p.1.coeff (permIdx (1 : Equiv.Perm (Fin n)))) h
  rw [coeff_target_perm] at h0
  have hz : ((0 : Hom K n n).1).coeff (permIdx (1 : Equiv.Perm (Fin n))) = 0 := by
    change (0 : Poly K n).coeff _ = 0
    simp
  rw [hz] at h0
  exact one_ne_zero h0

/-! ### Differential action `act`, `diff`, `diff_monomial`, `diff_comp`, `euler`, `pair_perfect` -/

theorem falling_add (m a b : ℕ) :
    m.descFactorial (b + a) = (m - b).descFactorial a * m.descFactorial b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.add_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, ih]
    have hsub : m - b - a = m - (b + a) := by omega
    rw [hsub]
    ring

/-- Falling-factorial product coefficient for monomial differentiation. -/
def fallCoeff {n : ℕ} (α β : Idx n) : ℕ :=
  ∏ g : Cell n, (β g).descFactorial (α g)

theorem fallCoeff_zero_left {n : ℕ} (β : Idx n) : fallCoeff (0 : Idx n) β = 1 := by
  simp [fallCoeff]

theorem fallCoeff_single {n : ℕ} (g : Cell n) (β : Idx n) :
    fallCoeff (Finsupp.single g 1) β = β g := by
  classical
  unfold fallCoeff
  rw [Finset.prod_eq_single g]
  · simp
  · intro h _ hne
    have hz : (Finsupp.single g 1) h = 0 := Finsupp.single_eq_of_ne hne
    rw [hz, Nat.descFactorial_zero]
  · intro h; exact (h (Finset.mem_univ g)).elim

theorem fallCoeff_add {n : ℕ} (α β γ : Idx n) :
    fallCoeff (α + β) γ = fallCoeff α (γ - β) * fallCoeff β γ := by
  unfold fallCoeff
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun g _ => ?_)
  simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
  rw [add_comm (α g) (β g)]
  exact falling_add (γ g) (α g) (β g)

theorem fallCoeff_self {n : ℕ} (α : Idx n) :
    fallCoeff α α = ∏ g : Cell n, (α g).factorial := by
  unfold fallCoeff
  refine Finset.prod_congr rfl (fun g _ => Nat.descFactorial_self (α g))

theorem nat_prod_pos {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∀ x ∈ s, 0 < f x) → 0 < ∏ x ∈ s, f x := by
  classical
  refine Finset.induction_on s (fun _ => by simp) (fun a s ha ih h => ?_)
  rw [Finset.prod_insert ha]
  exact Nat.mul_pos (h a (Finset.mem_insert_self a s))
    (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

theorem fallCoeff_self_pos {n : ℕ} (α : Idx n) : 0 < fallCoeff α α := by
  rw [fallCoeff_self]
  exact nat_prod_pos Finset.univ _ (fun g _ => Nat.factorial_pos (α g))

/-- Action of a basis monomial differential operator `α` on a basis monomial `β`. -/
noncomputable def actMonomial (K : Type u) [Field K] {n : ℕ} (α β : Idx n) : Poly K n :=
  if α ≤ β then MvPolynomial.monomial (β - α) ((fallCoeff α β : ℕ) : K) else 0

/-- Raw differential action on polynomials. -/
noncomputable def actFun (K : Type u) [Field K] (n : ℕ) (f p : Poly K n) : Poly K n :=
  ∑ α ∈ f.support, ∑ β ∈ p.support, (f.coeff α * p.coeff β) • actMonomial K α β

theorem actFun_eq_sum {K : Type u} [Field K] {n : ℕ} (f p : Poly K n)
    (sf sp : Finset (Idx n)) (hsf : f.support ⊆ sf) (hsp : p.support ⊆ sp) :
    actFun K n f p = ∑ α ∈ sf, ∑ β ∈ sp, (f.coeff α * p.coeff β) • actMonomial K α β := by
  unfold actFun
  rw [Finset.sum_subset hsf]
  · refine Finset.sum_congr rfl (fun α _ => ?_)
    refine Finset.sum_subset hsp (fun β _ hnot => ?_)
    have hz : p.coeff β = 0 := by simpa [MvPolynomial.mem_support_iff] using hnot
    simp [hz]
  · intro α _ hnot
    have hz : f.coeff α = 0 := by simpa [MvPolynomial.mem_support_iff] using hnot
    simp [hz]

/-- Bilinear differential action `act : Poly K n →ₗ[K] Poly K n →ₗ[K] Poly K n`. -/
noncomputable def act (K : Type u) [Field K] (n : ℕ) :
    Poly K n →ₗ[K] Poly K n →ₗ[K] Poly K n :=
  LinearMap.mk₂ K
    (actFun K n)
    (fun f₁ f₂ p => by
      classical
      let sf := f₁.support ∪ f₂.support
      have h12 : (f₁ + f₂).support ⊆ sf := MvPolynomial.support_add
      rw [actFun_eq_sum (f₁ + f₂) p sf p.support h12 (Finset.Subset.refl _),
        actFun_eq_sum f₁ p sf p.support Finset.subset_union_left (Finset.Subset.refl _),
        actFun_eq_sum f₂ p sf p.support Finset.subset_union_right (Finset.Subset.refl _)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, add_smul])
    (fun c f p => by
      classical
      have hc : (c • f).support ⊆ f.support := by
        intro α hα
        rw [MvPolynomial.mem_support_iff] at hα ⊢
        rw [MvPolynomial.coeff_smul, smul_eq_mul] at hα
        exact right_ne_zero_of_mul hα
      rw [actFun_eq_sum (c • f) p f.support p.support hc (Finset.Subset.refl _)]
      unfold actFun
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc, smul_smul])
    (fun f p₁ p₂ => by
      classical
      let sp := p₁.support ∪ p₂.support
      have h12 : (p₁ + p₂).support ⊆ sp := MvPolynomial.support_add
      rw [actFun_eq_sum f (p₁ + p₂) f.support sp (Finset.Subset.refl _) h12,
        actFun_eq_sum f p₁ f.support sp (Finset.Subset.refl _) Finset.subset_union_left,
        actFun_eq_sum f p₂ f.support sp (Finset.Subset.refl _) Finset.subset_union_right]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, add_smul])
    (fun c f p => by
      classical
      have hc : (c • p).support ⊆ p.support := by
        intro β hβ
        rw [MvPolynomial.mem_support_iff] at hβ ⊢
        rw [MvPolynomial.coeff_smul, smul_eq_mul] at hβ
        exact right_ne_zero_of_mul hβ
      rw [actFun_eq_sum f (c • p) f.support p.support (Finset.Subset.refl _) hc]
      unfold actFun
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [MvPolynomial.coeff_smul, smul_eq_mul, smul_smul]
      congr 1; ring)

theorem act_monomial (K : Type u) [Field K] {n : ℕ} (α β : Idx n) (a b : K) :
    act K n (MvPolynomial.monomial α a) (MvPolynomial.monomial β b) =
      if α ≤ β then MvPolynomial.monomial (β - α) (a * b * ((fallCoeff α β : ℕ) : K)) else 0 := by
  classical
  change actFun K n (MvPolynomial.monomial α a) (MvPolynomial.monomial β b) = _
  have hs1 : (MvPolynomial.monomial α a).support ⊆ {α} := MvPolynomial.support_monomial_subset
  have hs2 : (MvPolynomial.monomial β b).support ⊆ {β} := MvPolynomial.support_monomial_subset
  rw [actFun_eq_sum _ _ {α} {β} hs1 hs2]
  simp only [Finset.sum_singleton, MvPolynomial.coeff_monomial, ↓reduceIte, actMonomial]
  split_ifs with h
  · rw [MvPolynomial.smul_monomial, smul_eq_mul]
  · simp

theorem diff_monomial (K : Type u) [Field K] (n : ℕ) (α β : Idx n) :
    act K n (MvPolynomial.monomial α 1) (MvPolynomial.monomial β 1) =
      if α ≤ β then MvPolynomial.monomial (β - α) ((fallCoeff α β : ℕ) : K) else 0 := by
  rw [act_monomial]
  simp

theorem act_one (K : Type u) [Field K] (n : ℕ) (p : Poly K n) :
    act K n 1 p = p := by
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  have h1 : (1 : Poly K n) = MvPolynomial.monomial 0 1 := by
    rw [← MvPolynomial.C_apply, map_one]
  rw [h1, act_monomial]
  simp [fallCoeff_zero_left]

theorem act_X (K : Type u) [Field K] (n : ℕ) (g : Cell n) (p : Poly K n) :
    act K n (MvPolynomial.X g) p = MvPolynomial.pderiv g p := by
  classical
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [MvPolynomial.X, act_monomial, fallCoeff_single, MvPolynomial.pderiv_monomial]
  by_cases h : Finsupp.single g 1 ≤ β
  · simp only [h, ↓reduceIte, one_mul]
  · simp only [h, ↓reduceIte]
    have hzero : β g = 0 := by
      by_contra hne
      apply h
      intro x
      by_cases hx : x = g
      · subst hx
        have h1 : 1 ≤ β x := by omega
        simpa using h1
      · rw [Finsupp.single_eq_of_ne hx]
        exact Nat.zero_le _
    simp [hzero]

theorem act_mul_monomial (K : Type u) [Field K] (n : ℕ) (α β γ : Idx n) (a b c : K) :
    act K n (MvPolynomial.monomial α a * MvPolynomial.monomial β b) (MvPolynomial.monomial γ c) =
      act K n (MvPolynomial.monomial α a)
        (act K n (MvPolynomial.monomial β b) (MvPolynomial.monomial γ c)) := by
  rw [MvPolynomial.monomial_mul_monomial, act_monomial, act_monomial]
  by_cases hβ : β ≤ γ
  · simp only [hβ, ↓reduceIte]
    rw [act_monomial]
    by_cases hα : α ≤ γ - β
    · have hαβ : α + β ≤ γ := by
        intro x
        have h1 := hα x
        have h2 := hβ x
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply] at h1 ⊢
        omega
      simp only [hα, hαβ, ↓reduceIte]
      rw [fallCoeff_add]
      have hsub : γ - (α + β) = γ - β - α := by
        ext x
        simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply]
        omega
      rw [hsub, Nat.cast_mul]
      congr 1; ring
    · have hnot : ¬ (α + β ≤ γ) := by
        intro hle
        apply hα
        intro x
        have h1 := hle x
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply] at h1 ⊢
        omega
      simp only [hα, hnot, ↓reduceIte]
  · have hnot : ¬ (α + β ≤ γ) := by
      intro hle
      exact hβ (le_trans le_add_self hle)
    simp only [hβ, hnot, ↓reduceIte, map_zero]

theorem act_mul (K : Type u) [Field K] (n : ℕ) (f g p : Poly K n) :
    act K n (f * g) p = act K n f (act K n g p) := by
  induction f using MvPolynomial.induction_on' with
  | monomial α a =>
    induction g using MvPolynomial.induction_on' with
    | monomial β b =>
      induction p using MvPolynomial.induction_on' with
      | monomial γ c => exact act_mul_monomial K n α β γ a b c
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | add g₁ g₂ h₁ h₂ => rw [mul_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, h₁, h₂]
  | add f₁ f₂ h₁ h₂ => rw [add_mul, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h₁, h₂]

theorem act_comm (K : Type u) [Field K] (n : ℕ) (f g p : Poly K n) :
    act K n f (act K n g p) = act K n g (act K n f p) := by
  rw [← act_mul, mul_comm, act_mul]

theorem act_isHomogeneous {K : Type u} [Field K] {n j d : ℕ}
    {f p : Poly K n} (hf : f.IsHomogeneous j) (hp : p.IsHomogeneous d) :
    (act K n f p).IsHomogeneous (d - j) := by
  rw [f.as_sum, p.as_sum]
  simp only [map_sum, LinearMap.sum_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun β hβ => ?_)
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun α hα => ?_)
  rw [act_monomial]
  split_ifs with hle
  · refine isHomogeneous_monomial_of_deg (β - α) _ ?_
    have hdα : idxDeg α = j := hf (MvPolynomial.mem_support_iff.mp hα)
    have hdβ : idxDeg β = d := hp (MvPolynomial.mem_support_iff.mp hβ)
    rw [← hdβ, ← hdα]
    exact idxDeg_tsub hle
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem act_over {K : Type u} [Field K] {n j d : ℕ}
    {f p : Poly K n} (hf : f.IsHomogeneous j) (hp : p.IsHomogeneous d) (hgt : d < j) :
    act K n f p = 0 := by
  rw [f.as_sum, p.as_sum]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero (fun β hβ => Finset.sum_eq_zero (fun α hα => ?_))
  rw [act_monomial]
  have hnot : ¬ (α ≤ β) := by
    intro hle
    have hdα : idxDeg α = j := hf (MvPolynomial.mem_support_iff.mp hα)
    have hdβ : idxDeg β = d := hp (MvPolynomial.mem_support_iff.mp hβ)
    have hdeg_le : idxDeg α ≤ idxDeg β := idxDeg_le_of_le hle
    omega
  simp [hnot]

/-- Graded differential action `Op K n j →ₗ[K] Hom K n d →ₗ[K] Hom K n (d - j)`. -/
noncomputable def diff (K : Type u) [Field K] (n j d : ℕ) (_h : j ≤ d) :
    Op K n j →ₗ[K] Hom K n d →ₗ[K] Hom K n (d - j) :=
  LinearMap.mk₂ K
    (fun f p => ⟨act K n f.val.1 p.1,
      (MvPolynomial.mem_homogeneousSubmodule (d - j) _).mpr
        (act_isHomogeneous
          ((MvPolynomial.mem_homogeneousSubmodule j f.val.1).mp f.val.2)
          ((MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2))⟩)
    (fun f₁ f₂ p => by
      apply Subtype.ext
      change act K n (f₁.val.1 + f₂.val.1) p.1 = act K n f₁.val.1 p.1 + act K n f₂.val.1 p.1
      rw [map_add, LinearMap.add_apply])
    (fun c f p => by
      apply Subtype.ext
      change act K n (c • f.val.1) p.1 = c • act K n f.val.1 p.1
      rw [map_smul, LinearMap.smul_apply])
    (fun f p₁ p₂ => by
      apply Subtype.ext
      change act K n f.val.1 (p₁.1 + p₂.1) = act K n f.val.1 p₁.1 + act K n f.val.1 p₂.1
      rw [map_add])
    (fun c f p => by
      apply Subtype.ext
      change act K n f.val.1 (c • p.1) = c • act K n f.val.1 p.1
      rw [map_smul])

theorem diff_val {K : Type u} [Field K] {n j d : ℕ} (h : j ≤ d) (f : Op K n j) (p : Hom K n d) :
    (diff K n j d h f p).1 = act K n f.val.1 p.1 := rfl

theorem diff_comp {K : Type u} [Field K] {n j k d : ℕ} (h : j + k ≤ d)
    (a : Op K n j) (b : Op K n k) (p : Hom K n d) :
    (diff K n (j + k) d h (mulOp K n j k a b) p).1 =
      (diff K n j (d - k) (by omega) a (diff K n k d (by omega) b p)).1 := by
  simp only [diff_val, mulOp_val]
  exact act_mul K n a.val.1 b.val.1 p.1

/-- Euler's homogeneous identity: `∑ g, X_g * ∂_g p = d • p` for `p ∈ Hom K n d`. -/
theorem euler (K : Type u) [Field K] (n d : ℕ) (p : Hom K n d) :
    ∑ g : Cell n, MvPolynomial.X g * MvPolynomial.pderiv g p.1 = (d : K) • p.1 := by
  classical
  have hp : p.1.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2
  conv_lhs => rw [p.1.as_sum]
  conv_rhs => rw [p.1.as_sum, Finset.smul_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun β hβ => ?_)
  have hdeg : idxDeg β = d := hp (MvPolynomial.mem_support_iff.mp hβ)
  have hterm : ∀ g : Cell n,
      MvPolynomial.X g * MvPolynomial.pderiv g (MvPolynomial.monomial β (p.1.coeff β)) =
        (β g : K) • MvPolynomial.monomial β (p.1.coeff β) := by
    intro g
    rw [MvPolynomial.pderiv_monomial]
    by_cases h0 : β g = 0
    · simp [h0]
    · have hle : Finsupp.single g 1 ≤ β := by
        intro x
        by_cases hx : x = g
        · subst hx
          have h1 : 1 ≤ β x := by omega
          simpa using h1
        · rw [Finsupp.single_eq_of_ne hx]
          exact Nat.zero_le _
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.smul_monomial,
        smul_eq_mul, mul_comm (β g : K), add_tsub_cancel_of_le hle]
  simp_rw [hterm]
  rw [← Finset.sum_smul]
  congr 1
  rw [← hdeg, idxDeg_eq_sum, Nat.cast_sum]

/-- Perfect pairing `Op K n j →ₗ[K] Hom K n j →ₗ[K] K` via constant coefficient of `act`. -/
noncomputable def actPair (K : Type u) [Field K] (n j : ℕ) :
    Op K n j →ₗ[K] Hom K n j →ₗ[K] K :=
  LinearMap.mk₂ K
    (fun f p => (act K n f.val.1 p.1).coeff (0 : Idx n))
    (fun f₁ f₂ p => by
      change (act K n (f₁.val.1 + f₂.val.1) p.1).coeff 0 =
        (act K n f₁.val.1 p.1).coeff 0 + (act K n f₂.val.1 p.1).coeff 0
      rw [map_add, LinearMap.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply])
    (fun c f p => by
      change (act K n (c • f.val.1) p.1).coeff 0 = c • (act K n f.val.1 p.1).coeff 0
      rw [map_smul, LinearMap.smul_apply, MvPolynomial.coeff_smul])
    (fun f p₁ p₂ => by
      change (act K n f.val.1 (p₁.1 + p₂.1)).coeff 0 =
        (act K n f.val.1 p₁.1).coeff 0 + (act K n f.val.1 p₂.1).coeff 0
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply])
    (fun c f p => by
      change (act K n f.val.1 (c • p.1)).coeff 0 = c • (act K n f.val.1 p.1).coeff 0
      rw [map_smul, MvPolynomial.coeff_smul])

theorem actPair_monomial (K : Type u) [Field K] {n j : ℕ}
    (α β : Idx n) (hα : idxDeg α = j) (hβ : idxDeg β = j) :
    actPair K n j (opMonomial K α hα) (homMonomial K β hβ) =
      if α = β then ((fallCoeff α α : ℕ) : K) else 0 := by
  change (act K n (MvPolynomial.monomial α 1) (MvPolynomial.monomial β 1)).coeff (0 : Idx n) = _
  rw [diff_monomial]
  by_cases hEq : α = β
  · subst hEq
    simp
  · simp only [hEq, ↓reduceIte]
    split_ifs with hle
    · rw [MvPolynomial.coeff_monomial]
      have hne0 : β - α ≠ 0 := by
        intro hz
        have : β ≤ α := tsub_eq_zero_iff_le.mp hz
        exact hEq (le_antisymm hle this)
      simp [hne0]
    · simp

theorem actPair_left_nondeg (K : Type u) [Field K] [CharZero K] (n j : ℕ)
    (f : Op K n j) (h : ∀ p : Hom K n j, actPair K n j f p = 0) : f = 0 := by
  apply Op.ext; apply Subtype.ext
  ext α
  have hz0 : ((0 : Op K n j).val.1).coeff α = 0 := by
    change (0 : Poly K n).coeff α = 0
    simp
  rw [hz0]
  by_cases hdeg : idxDeg α = j
  · have heval := h (homMonomial K α hdeg)
    change (act K n f.val.1 (MvPolynomial.monomial α 1)).coeff (0 : Idx n) = 0 at heval
    rw [f.val.1.as_sum, map_sum, LinearMap.sum_apply, MvPolynomial.coeff_sum] at heval
    have hsum :
        ∑ β ∈ f.val.1.support,
            (act K n (MvPolynomial.monomial β (f.val.1.coeff β))
              (MvPolynomial.monomial α 1)).coeff (0 : Idx n) =
          f.val.1.coeff α * ((fallCoeff α α : ℕ) : K) := by
      by_cases hmem : α ∈ f.val.1.support
      · rw [Finset.sum_eq_single α]
        · rw [act_monomial]
          simp
        · intro β _ hne
          rw [act_monomial]
          split_ifs with hle
          · rw [MvPolynomial.coeff_monomial]
            have hne0 : α - β ≠ 0 := by
              intro hz
              exact hne (le_antisymm hle (tsub_eq_zero_iff_le.mp hz))
            simp [hne0]
          · simp
        · intro hnot; exact (hnot hmem).elim
      · have hcz : f.val.1.coeff α = 0 := by
          simpa [MvPolynomial.mem_support_iff] using hmem
        rw [hcz, zero_mul]
        refine Finset.sum_eq_zero (fun β hβ => ?_)
        have hne : β ≠ α := fun heq => hmem (heq ▸ hβ)
        rw [act_monomial]
        split_ifs with hle
        · rw [MvPolynomial.coeff_monomial]
          have hne0 : α - β ≠ 0 := by
            intro hz
            exact hne (le_antisymm hle (tsub_eq_zero_iff_le.mp hz))
          simp [hne0]
        · simp
    rw [hsum] at heval
    have hpos : ((fallCoeff α α : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (fallCoeff_self_pos α))
    exact (mul_eq_zero.mp heval).resolve_right hpos
  · by_contra hnz
    exact hdeg ((MvPolynomial.mem_homogeneousSubmodule j f.val.1).mp f.val.2 hnz)

theorem actPair_right_nondeg (K : Type u) [Field K] [CharZero K] (n j : ℕ)
    (p : Hom K n j) (h : ∀ f : Op K n j, actPair K n j f p = 0) : p = 0 := by
  apply Subtype.ext
  ext α
  have hz0 : ((0 : Hom K n j).1).coeff α = 0 := by
    change (0 : Poly K n).coeff α = 0
    simp
  rw [hz0]
  by_cases hdeg : idxDeg α = j
  · have heval := h (opMonomial K α hdeg)
    change (act K n (MvPolynomial.monomial α 1) p.1).coeff (0 : Idx n) = 0 at heval
    rw [p.1.as_sum, map_sum, MvPolynomial.coeff_sum] at heval
    have hsum :
        ∑ β ∈ p.1.support,
            (act K n (MvPolynomial.monomial α 1)
              (MvPolynomial.monomial β (p.1.coeff β))).coeff (0 : Idx n) =
          p.1.coeff α * ((fallCoeff α α : ℕ) : K) := by
      by_cases hmem : α ∈ p.1.support
      · rw [Finset.sum_eq_single α]
        · rw [act_monomial]
          simp
        · intro β _ hne
          rw [act_monomial]
          split_ifs with hle
          · rw [MvPolynomial.coeff_monomial]
            have hne0 : β - α ≠ 0 := by
              intro hz
              exact hne (le_antisymm (tsub_eq_zero_iff_le.mp hz) hle)
            simp [hne0]
          · simp
        · intro hnot; exact (hnot hmem).elim
      · have hcz : p.1.coeff α = 0 := by
          simpa [MvPolynomial.mem_support_iff] using hmem
        rw [hcz, zero_mul]
        refine Finset.sum_eq_zero (fun β hβ => ?_)
        have hne : β ≠ α := fun heq => hmem (heq ▸ hβ)
        rw [act_monomial]
        split_ifs with hle
        · rw [MvPolynomial.coeff_monomial]
          have hne0 : β - α ≠ 0 := by
            intro hz
            exact hne (le_antisymm (tsub_eq_zero_iff_le.mp hz) hle)
          simp [hne0]
        · simp
    rw [hsum] at heval
    have hpos : ((fallCoeff α α : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (fallCoeff_self_pos α))
    exact (mul_eq_zero.mp heval).resolve_right hpos
  · by_contra hnz
    exact hdeg ((MvPolynomial.mem_homogeneousSubmodule j p.1).mp p.2 hnz)

/-- Perfect pairing equivalence `Op K n j ≃ₗ[K] Dual K (Hom K n j)` in characteristic zero. -/
noncomputable def pair_perfect (K : Type u) [Field K] [CharZero K] (n j : ℕ) :
    Op K n j ≃ₗ[K] Module.Dual K (Hom K n j) := by
  have hinj : Function.Injective (actPair K n j) := by
    intro f₁ f₂ h
    have h0 : actPair K n j (f₁ - f₂) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (actPair_left_nondeg K n j (f₁ - f₂) (fun p => by
      simpa using congrArg (fun φ => φ p) h0))
  have hfin : Module.finrank K (Op K n j) = Module.finrank K (Module.Dual K (Hom K n j)) := by
    rw [Subspace.dual_finrank_eq]
    exact LinearEquiv.finrank_eq (opToHom K n j)
  exact LinearEquiv.ofBijective (actPair K n j)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Degree-2 physical annihilator subspace `J_phys = {Q ∈ Op_2 | act Q P = 0}`. -/
noncomputable def J_phys (K : Type u) [Field K] (n : ℕ) (n2 : 2 ≤ n) : Submodule K (Op K n 2) :=
  LinearMap.ker ((diff K n 2 n n2).flip (target K n))

/-- Dimension `J_*` of the degree-2 physical annihilator subspace. -/
noncomputable def Jstar (K : Type u) [Field K] (n : ℕ) (n2 : 2 ≤ n) : ℕ :=
  Module.finrank K (J_phys K n n2)

theorem op_deg2_finrank_le (K : Type u) [Field K] (n : ℕ) :
    Module.finrank K (Op K n 2) ≤ n ^ 4 := by
  classical
  let φ : (Cell n × Cell n → K) →ₗ[K] Op K n 2 :=
    { toFun := fun c => ∑ pair : Cell n × Cell n,
        c pair • mulOp K n 1 1 (opX K n pair.1) (opX K n pair.2)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hsur : Function.Surjective φ := by
    intro a
    have ha : a.val.1.IsHomogeneous 2 := (MvPolynomial.mem_homogeneousSubmodule 2 a.val.1).mp a.val.2
    have hmon : ∀ α : Idx n, idxDeg α = 2 →
        ∃ p : Cell n × Cell n, (mulOp K n 1 1 (opX K n p.1) (opX K n p.2)).val.1 =
          MvPolynomial.monomial α 1 := by
      intro α hdeg
      have hex₁ : ∃ g₁ : Cell n, 0 < α g₁ := by
        by_contra hno
        push Not at hno
        have h0 : idxDeg α = 0 := by
          rw [idxDeg_eq_sum]
          exact Finset.sum_eq_zero (fun g _ => Nat.le_zero.mp (hno g))
        omega
      obtain ⟨g₁, hg₁⟩ := hex₁
      let β : Idx n := α - Finsupp.single g₁ 1
      have hle₁ : Finsupp.single g₁ 1 ≤ α := by
        intro x
        by_cases hx : x = g₁
        · subst hx
          have h1 : 1 ≤ α x := by omega
          simpa using h1
        · rw [Finsupp.single_eq_of_ne hx]; exact Nat.zero_le _
      have hdegβ : idxDeg β = 1 := by
        have := idxDeg_tsub hle₁
        rw [hdeg, idxDeg_single] at this
        exact this
      have hex₂ : ∃ g₂ : Cell n, 0 < β g₂ := by
        by_contra hno
        push Not at hno
        have h0 : idxDeg β = 0 := by
          rw [idxDeg_eq_sum]
          exact Finset.sum_eq_zero (fun g _ => Nat.le_zero.mp (hno g))
        omega
      obtain ⟨g₂, hg₂⟩ := hex₂
      have hle₂ : Finsupp.single g₂ 1 ≤ β := by
        intro x
        by_cases hx : x = g₂
        · subst hx
          have h1 : 1 ≤ β x := by omega
          simpa using h1
        · rw [Finsupp.single_eq_of_ne hx]; exact Nat.zero_le _
      have hβeq : β = Finsupp.single g₂ 1 := by
        let rem : Idx n := β - Finsupp.single g₂ 1
        have hrem : idxDeg rem = 0 := by
          change idxDeg (β - Finsupp.single g₂ 1) = 0
          rw [idxDeg_tsub hle₂, hdegβ, idxDeg_single]
        have hzero : rem = 0 := by
          ext x
          have hle_sum : rem x ≤ idxDeg rem := by
            rw [idxDeg_eq_sum]
            exact Finset.single_le_sum (f := fun y => rem y)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega
        exact le_antisymm (tsub_eq_zero_iff_le.mp hzero) hle₂
      have hαeq : α = Finsupp.single g₁ 1 + Finsupp.single g₂ 1 := by
        rw [← hβeq, add_comm]
        exact (tsub_add_cancel_of_le hle₁).symm
      refine ⟨(g₁, g₂), ?_⟩
      rw [mulOp_val, opX_val, opX_val, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, hαeq]
    have hmem : ∀ α : Idx n, (hα : α ∈ a.val.1.support) →
        (⟨⟨MvPolynomial.monomial α (a.val.1.coeff α),
          (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr
            (isHomogeneous_monomial_of_deg α _ (ha (MvPolynomial.mem_support_iff.mp hα)))⟩⟩ :
          Op K n 2) ∈ LinearMap.range φ := by
      intro α hα
      obtain ⟨p, hp⟩ := hmon α (ha (MvPolynomial.mem_support_iff.mp hα))
      refine ⟨fun q => if q = p then a.val.1.coeff α else 0, ?_⟩
      apply Op.ext; apply Subtype.ext
      change (∑ q : Cell n × Cell n,
        (if q = p then a.val.1.coeff α else 0) •
          (mulOp K n 1 1 (opX K n q.1) (opX K n q.2))).val.1 = _
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte]
        change a.val.1.coeff α • (mulOp K n 1 1 (opX K n p.1) (opX K n p.2)).val.1 = _
        rw [hp, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      · intro q _ hne; simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have ha_eq : a = ∑ α ∈ a.val.1.support.attach,
        (⟨⟨MvPolynomial.monomial α.1 (a.val.1.coeff α.1),
          (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr
            (isHomogeneous_monomial_of_deg α.1 _ (ha (MvPolynomial.mem_support_iff.mp α.2)))⟩⟩ :
          Op K n 2) := by
      apply Op.ext; apply Subtype.ext
      rw [Op.val_finset_sum, Submodule.coe_sum]
      conv_lhs => rw [a.val.1.as_sum]
      symm
      exact Finset.sum_attach a.val.1.support (fun α => MvPolynomial.monomial α (a.val.1.coeff α))
    rw [ha_eq]
    exact Submodule.sum_mem _ (fun (α : {x // x ∈ a.val.1.support}) _ => hmem α.1 α.2)
  have hle := LinearMap.finrank_le_finrank_of_surjective hsur
  have hcard : Module.finrank K (Cell n × Cell n → K) = n ^ 4 := by
    rw [Module.finrank_pi_fintype]
    simp [Fintype.card_prod, Fintype.card_fin]
    ring
  omega

theorem Jstar_le_pow4 (K : Type u) [Field K] (n : ℕ) (n2 : 2 ≤ n) :
    Jstar K n n2 ≤ n ^ 4 :=
  le_trans (Submodule.finrank_le (J_phys K n n2)) (op_deg2_finrank_le K n)

end PermExit1P3C

end
