module

public import PermExit1P3C.NumericT
public import PermExit1P3C.EvalBase

@[expose] public section

namespace PermExit1P3C

open scoped BigOperators
open Module

universe u v

/-! ### Shared root-side tag, `μ(x) = min(x, 1 - x)`, and `FirstEq` -/

/-- The two radical lifts (`inRoot` for `l_j`, `outRoot` for `d'_j`). -/
inductive RootSide : Type
  | inRoot
  | outRoot
  deriving DecidableEq

instance instFintypeRootSide : Fintype RootSide where
  elems := {.inRoot, .outRoot}
  complete := fun x => by cases x <;> simp

/-- Symmetric distance to the endpoints `μ(x) = min(x, 1 - x)`. -/
def muHat (x : ℝ) : ℝ := min x (1 - x)

theorem muHat_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ muHat x := by
  unfold muHat
  exact le_min h0 (by linarith)

theorem muHat_le_self (x : ℝ) : muHat x ≤ x := min_le_left _ _

theorem muHat_le_one_sub (x : ℝ) : muHat x ≤ 1 - x := min_le_right _ _

theorem muHat_le_half (x : ℝ) : muHat x ≤ (1 : ℝ) / 2 := by
  unfold muHat
  by_cases hx : x ≤ (1 : ℝ) / 2
  · exact le_trans (min_le_left _ _) hx
  · exact le_trans (min_le_right _ _) (by linarith)

theorem muHat_lipschitz (x y : ℝ) : |muHat x - muHat y| ≤ |x - y| := by
  unfold muHat
  rw [abs_le]
  constructor
  · by_cases hx : x ≤ 1 - x
    · rw [min_eq_left hx]
      have hy : min y (1 - y) ≤ y := min_le_left _ _
      have hab : y - x ≤ |x - y| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · rw [min_eq_right (le_of_not_ge hx)]
      have hy : min y (1 - y) ≤ 1 - y := min_le_right _ _
      have hab : x - y ≤ |x - y| := le_abs_self _
      linarith
  · by_cases hy : y ≤ 1 - y
    · rw [min_eq_left hy]
      have hx : min x (1 - x) ≤ x := min_le_left _ _
      have hab : x - y ≤ |x - y| := le_abs_self _
      linarith
    · rw [min_eq_right (le_of_not_ge hy)]
      have hx : min x (1 - x) ≤ 1 - x := min_le_right _ _
      have hab : y - x ≤ |x - y| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith

theorem muHat_of_le_three_quarters {x : ℝ} (h0 : 0 ≤ x) (h34 : x ≤ (3 : ℝ) / 4) :
    x ≤ 3 * muHat x := by
  unfold muHat
  by_cases hx : x ≤ (1 : ℝ) / 2
  · have hmin : min x (1 - x) = x := min_eq_left (by linarith)
    rw [hmin]
    linarith
  · have hmin : min x (1 - x) = 1 - x := min_eq_right (by linarith)
    rw [hmin]
    linarith

theorem muHat_of_nat_div (v C : ℕ) (hC : 0 < C) (hv : v ≤ C) :
    muHat ((v : ℝ) / (C : ℝ)) = ((min v (C - v) : ℕ) : ℝ) / (C : ℝ) := by
  unfold muHat
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hsub : (1 : ℝ) - (v : ℝ) / (C : ℝ) = ((C - v : ℕ) : ℝ) / (C : ℝ) := by
    have hnat : ((C - v : ℕ) : ℝ) + (v : ℝ) = (C : ℝ) := by exact_mod_cast Nat.sub_add_cancel hv
    field_simp [ne_of_gt hCpos]
    linarith
  rw [hsub]
  by_cases h : v ≤ C - v
  · rw [min_eq_left h, min_eq_left]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt hCpos)
  · have h' : C - v ≤ v := Nat.le_of_not_le h
    rw [min_eq_right h', min_eq_right]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h') (le_of_lt hCpos)

/-! ### Exact `IndexOrder` element-predecessor helpers and `FirstEq` -/

/-- Strict predecessors of an element `i : ι` under an `IndexOrder ι`. -/
noncomputable def IndexOrder.beforeEl {ι : Type v} [Fintype ι] (e : IndexOrder ι) (i : ι) : Finset ι :=
  e.before (e.enum.symm i)

theorem IndexOrder.mem_beforeEl_iff {ι : Type v} [Fintype ι] (e : IndexOrder ι) (i k : ι) :
    k ∈ e.beforeEl i ↔ e.enum.symm k < e.enum.symm i :=
  e.mem_before_iff (e.enum.symm i) k

theorem IndexOrder.not_mem_beforeEl {ι : Type v} [Fintype ι] (e : IndexOrder ι) (i : ι) :
    i ∉ e.beforeEl i := by
  rw [IndexOrder.mem_beforeEl_iff]
  exact lt_irrefl _

/-- Strict predecessors of index `t` under a subset enumeration `τ : Fin D.card ≃ ↥D`. -/
noncomputable def beforeOfEquiv {ι : Type v} {D : Finset ι} (τ : Fin D.card ≃ ↥D)
    (t : Fin D.card) : Finset ι := by
  classical
  exact (Finset.univ.filter (fun s : Fin D.card => s < t)).image (fun s => (τ s).1)

theorem mem_beforeOfEquiv_iff {ι : Type v} {D : Finset ι} (τ : Fin D.card ≃ ↥D)
    (t : Fin D.card) (x : ι) :
    x ∈ beforeOfEquiv τ t ↔ ∃ s : Fin D.card, s < t ∧ (τ s).1 = x := by
  classical
  unfold beforeOfEquiv
  simp

theorem not_mem_beforeOfEquiv {ι : Type v} {D : Finset ι} (τ : Fin D.card ≃ ↥D) (t : Fin D.card) :
    (τ t).1 ∉ beforeOfEquiv τ t := by
  rw [mem_beforeOfEquiv_iff]
  rintro ⟨s, hlt, heq⟩
  have hst : s = t := τ.injective (Subtype.ext heq)
  exact lt_irrefl t (hst ▸ hlt)

/-- Shared `F3.FirstEq` condition on the ordinary evaluation family. -/
def FirstEq (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n2 : 2 ≤ n)
    (D : Finset ι) (j : ℕ) (hj : j + 2 ≤ n) : Prop :=
  ∀ (τ : Fin D.card ≃ ↥D) (t : Fin D.card),
    Cbin n j * bInc (ordinary K n ι L n2) (beforeOfEquiv τ t) (τ t).1 (j + 2) hj =
    Cbin n (j + 2) * vInc (ordinary K n ι L n2) (beforeOfEquiv τ t) (τ t).1 j (by omega)

/-! ### Direct proof of `marked_pi_surjective` on real `MvPolynomial` via Euler's identity -/

theorem marked_pi_surjective {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n3 : 3 ≤ n}
    (dLift : GridLift K n ι L) {j : ℕ} (h : 1 ≤ j ∧ j ≤ n) :
    Function.Surjective ((marked K n ι L n3 dLift).π j) := by
  intro f
  let u : Cell n → Op K n (j - 1) :=
    fun g => ((j : K)⁻¹) • Op.mk (diff K n 1 j (by omega) (opX K n g) f.val)
  refine ⟨(markedEquivTrue K h).symm u, ?_⟩
  rw [marked_pi_true dLift h]
  apply Op.ext
  apply Subtype.ext
  rw [Op.val_finset_sum, Submodule.coe_sum]
  have hterm : ∀ g : Cell n,
      (opTransport (show j - 1 + 1 = j by omega)
        (mulOp K n (j - 1) 1 ((markedEquivTrue K h) ((markedEquivTrue K h).symm u) g)
          (opX K n g))).val.1 =
      (j : K)⁻¹ • (MvPolynomial.X g * MvPolynomial.pderiv g f.val.1) := by
    intro g
    rw [LinearEquiv.apply_symm_apply, opTransport_val, mulOp_val]
    have hu : (u g).val.1 = (j : K)⁻¹ • MvPolynomial.pderiv g f.val.1 := by
      change (j : K)⁻¹ • (act K n (MvPolynomial.X g) f.val.1) = _
      rw [act_X]
    have hx : (opX K n g).val.1 = MvPolynomial.X g := rfl
    rw [hu, hx, smul_mul_assoc, mul_comm (MvPolynomial.pderiv g f.val.1)]
  simp_rw [hterm]
  rw [← Finset.smul_sum, euler K n j f.val, smul_smul]
  have hjne : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [inv_mul_cancel₀ hjne, one_smul]

theorem ordinary_pi_surjective {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n} (j : ℕ) :
    Function.Surjective ((ordinary K n ι L n2).π j) :=
  Function.surjective_id

/-- Transport a homogeneous polynomial across an equality of degrees. -/
def homTransport {K : Type u} [Field K] {n d₁ d₂ : ℕ} (h : d₁ = d₂) (p : Hom K n d₁) :
    Hom K n d₂ :=
  ⟨p.1, h ▸ p.2⟩

/-- Transport an evaluation space element across an equality of degrees. -/
noncomputable def evalSpaceCast {K : Type u} [Field K] {n : ℕ} {tagged : Bool} {j₁ j₂ : ℕ}
    (h : j₁ = j₂) : evalSpace K n tagged j₁ ≃ₗ[K] evalSpace K n tagged j₂ := by
  subst h
  exact LinearEquiv.refl K _

/-! ### Upstream `F1 / F2 / F3 / P3_Core` slot, quotient, pairing, shadow, and descent hooks -/

/-- Data needed for deletion on the edge from m to m+1. The same lift acts
on the target and every parent. Quadratic multiplication alone skips this edge. -/
structure ContactEdge {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (m : ℕ) : Prop where
  lower : Function.Surjective (a.π m)
  upper : Function.Surjective (a.π (m + 1))
  lift : ∀ f : Op K n 1, ∃ μ : evalSpace K n a.tagged m →ₗ[K] evalSpace K n a.tagged (m + 1),
    ∀ x, (∀ i, a.e i (m + 1) (μ x) = opTransport (by omega) (mulOp K n 1 m f (a.e i m x))) ∧
      a.π (m + 1) (μ x) = opTransport (by omega) (mulOp K n 1 m f (a.π m x))

/-- No constraints at invalid levels, in particular no marked level zero. -/
def ContactCompatible {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) : Prop :=
  ∀ m, m + 1 ≤ n → a.valid m → a.valid (m + 1) → ContactEdge a m

theorem ordinary_contact {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n} :
    ContactCompatible (ordinary K n ι L n2) := by
  intro m _ _ _
  exact ⟨ordinary_pi_surjective _, ordinary_pi_surjective _, fun f =>
    ⟨(opTransport (by omega)).toLinearMap.comp (mulOp K n 1 m f), fun _ => ⟨fun _ => rfl, rfl⟩⟩⟩

/-- Named condition structure supplying the upstream `F1 / F2 / F3 / P3_Core` slot algebra,
true quotients, complementary pairing, board rank, full-parent shadow inequality,
`C09` width bound, contact descent, and `lowSide` comparison (pure named-parameter bundle). -/
structure SlotHooks (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n2 : 2 ≤ n) : Type (max (u + 1) v) where
  Phi : ι → ℕ → Type u
  instAddPhi : ∀ i j, AddCommGroup (Phi i j)
  instModPhi : ∀ i j, letI := instAddPhi i j; Module K (Phi i j)
  instFinPhi : ∀ i j, letI := instAddPhi i j; letI := instModPhi i j; Module.Finite K (Phi i j)
  Qi : ι → ℕ → Type u
  instAddQi : ∀ i j, AddCommGroup (Qi i j)
  instModQi : ∀ i j, letI := instAddQi i j; Module K (Qi i j)
  instFinQi : ∀ i j, letI := instAddQi i j; letI := instModQi i j; Module.Finite K (Qi i j)
  quotMap : ∀ i j,
    letI := instAddPhi i j; letI := instModPhi i j
    letI := instAddQi i j; letI := instModQi i j
    Phi i j →ₗ[K] Qi i j
  quotMap_surjective : ∀ i j, Function.Surjective (quotMap i j)
  readMap : ∀ i j, j ≤ n →
    letI := instAddQi i j; letI := instModQi i j
    Op K n j →ₗ[K] Qi i j
  embQi : ∀ i j, j ≤ n →
    letI := instAddQi i j; letI := instModQi i j
    Qi i j →ₗ[K] Hom K n (n - j)
  embQi_injective : ∀ i j (hj : j ≤ n), Function.Injective (embQi i j hj)
  embQi_readMap : ∀ i j (hj : j ≤ n) (f : Op K n j),
    embQi i j hj (readMap i j hj f) = diff K n j n hj f (term K n (L i))
  mulPhi : ∀ i j,
    letI := instAddPhi i j; letI := instModPhi i j
    letI := instAddPhi i (j + 2); letI := instModPhi i (j + 2)
    Op K n 2 →ₗ[K] Phi i j →ₗ[K] Phi i (j + 2)
  innerDim : ι → ℕ → ℕ
  outerDim : ι → ℕ → ℕ
  innerDim_eq : ∀ i j, j ≤ n →
    letI := instAddPhi i j; letI := instModPhi i j
    letI := instAddQi i j; letI := instModQi i j
    innerDim i j + Module.finrank K (Qi i j) = Module.finrank K (Phi i j)
  outerDim_eq : ∀ i j, j ≤ n →
    letI := instAddPhi i (n - j); letI := instModPhi i (n - j)
    outerDim i j + Module.finrank K (Phi i (n - j)) = Cbin n j
  pair_true : ∀ i j, j ≤ n →
    letI := instAddQi i j; letI := instModQi i j
    letI := instAddQi i (n - j); letI := instModQi i (n - j)
    Qi i j ≃ₗ[K] Module.Dual K (Qi i (n - j))
  pair_true_eval : ∀ i j (hj : j ≤ n) (f : Op K n j) (g : Op K n (n - j)),
    (pair_true i j hj (readMap i j hj f)) (readMap i (n - j) (Nat.sub_le n j) g) =
      actPair K n j f (homTransport (Nat.sub_sub_self hj)
        (diff K n (n - j) n (Nat.sub_le n j) g (term K n (L i))))
  board_rank_eq : ∀ j (hj : j ≤ n),
    Module.finrank K (LinearMap.range (targetMap (ordinary K n ι L n2) j hj)) = (Cbin n j) ^ 2
  FullAt : Parent K n → Prop
  FullAt_width : ∀ i, FullAt (L i) →
    letI := instAddPhi i 1; letI := instModPhi i 1
    Module.finrank K (Phi i 1) = n
  FullAt_Htrue : ∀ i j, j ≤ n → FullAt (L i) →
    letI := instAddQi i j; letI := instModQi i j
    Module.finrank K (Qi i j) = Cbin n j
  FullAt_doubleShadow : ∀ (a : EvalFamily K n ι L n2) (E : Finset ι) (i : ι),
    i ∉ E → FullAt (L i) → ∀ (j : ℕ) (hj : j + 2 ≤ n), a.valid j → a.valid (j + 2) →
      Cbin n (j + 2) * vInc a E i j (by omega) ≤ Cbin n j * bInc a E i (j + 2) hj
  widthBoundH : ∀ i j (_hj : j ≤ n),
    letI := instAddPhi i 1; letI := instModPhi i 1
    letI := instAddPhi i j; letI := instModPhi i j
    letI := instAddQi i j; letI := instModQi i j
    let r := midR n
    letI := instAddQi i r; letI := instModQi i r
    letI := instAddQi i (n - r); letI := instModQi i (n - r)
    letI := instAddQi i (r - 1); letI := instModQi i (r - 1)
    letI := instAddQi i (r + 1); letI := instModQi i (r + 1)
    let w := Module.finrank K (Phi i 1)
    let H := Module.finrank K (Qi i j)
    let P := Module.finrank K (Phi i j)
    H ≤ P ∧
    P ≤ (if j = 0 then 1 else if w = 0 then 0 else Nat.choose (w + j - 1) j) ∧
    (w ≤ r →
      2 * Module.finrank K (Qi i r) ≤ Cbin n r ∧
      Module.finrank K (Qi i (n - r)) = Module.finrank K (Qi i r) ∧
      (n = 2 * r ∧ 2 ≤ r →
        2 * Module.finrank K (Qi i (r - 1)) ≤ Cbin n (r - 1) ∧
        Module.finrank K (Qi i (r + 1)) = Module.finrank K (Qi i (r - 1))))
  contactDelete : ∀ (a : EvalFamily K n ι L n2) (E : Finset ι) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ n),
    a.valid (j - 1) → a.valid j → ContactEdge a (j - 1) →
      j ^ 2 * cRank a E j hj.2 ≤ (n - j + 1) ^ 2 * cRank a E (j - 1) (by omega)
  lowSide : ∀ i j (_hj : j ≤ n), 2 * j ≤ n → (∀ t, L i t ≠ 0) → ∀ v : ℕ,
    letI := instAddQi i j; letI := instModQi i j
    v ≤ Module.finrank K (Qi i j) →
      v + 2 * innerDim i j ≤ Cbin n j ∧
      muHat ((v : ℝ) / (Cbin n j : ℝ)) ≤
        2 * muHat (((v + innerDim i j : ℕ) : ℝ) / (Cbin n j : ℝ))

attribute [instance] SlotHooks.instAddPhi SlotHooks.instModPhi SlotHooks.instFinPhi
attribute [instance] SlotHooks.instAddQi SlotHooks.instModQi SlotHooks.instFinQi

namespace SlotHooks

variable {K : Type u} [Field K] [CharZero K] {n : ℕ}
  {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}

/-- Width `w_i = dim Φ_{i,1}` of parent `i`. -/
noncomputable def width (slot : SlotHooks K n ι L n2) (i : ι) : ℕ :=
  Module.finrank K (slot.Phi i 1)

/-- Dimension of the slot space `Φ_{i,j}`. -/
noncomputable def phiDim (slot : SlotHooks K n ι L n2) (i : ι) (j : ℕ) : ℕ :=
  Module.finrank K (slot.Phi i j)

/-- True quotient height `H_{i,j} = dim Q_{i,j}`. -/
noncomputable def Htrue (slot : SlotHooks K n ι L n2) (i : ι) (j : ℕ) : ℕ :=
  Module.finrank K (slot.Qi i j)

/-- Radical dimension selected by `ρ : RootSide`. -/
def rootDim (slot : SlotHooks K n ι L n2) (i : ι) (j : ℕ) : RootSide → ℕ
  | .inRoot => slot.innerDim i j
  | .outRoot => slot.outerDim i j

theorem Htrue_complement (slot : SlotHooks K n ι L n2) (i : ι) (j : ℕ) (hj : j ≤ n) :
    slot.Htrue i (n - j) = slot.Htrue i j := by
  unfold Htrue
  have h1 := LinearEquiv.finrank_eq (slot.pair_true i j hj)
  have h2 := Subspace.dual_finrank_eq (K := K) (V := slot.Qi i (n - j))
  omega

theorem phiDim_le_Cbin (slot : SlotHooks K n ι L n2) (i : ι) (j : ℕ) (hj : j ≤ n) :
    slot.phiDim i j ≤ Cbin n j := by
  have h := slot.outerDim_eq i (n - j) (Nat.sub_le n j)
  rw [Nat.sub_sub_self hj] at h
  have hsymm : Cbin n (n - j) = Cbin n j := Nat.choose_symm hj
  rw [hsymm] at h
  unfold phiDim
  omega

theorem Htrue_le_phiDim (slot : SlotHooks K n ι L n2) (i : ι) (j : ℕ) (hj : j ≤ n) :
    slot.Htrue i j ≤ slot.phiDim i j :=
  (slot.widthBoundH i j hj).1

theorem Htrue_le_Cbin (slot : SlotHooks K n ι L n2) (i : ι) (j : ℕ) (hj : j ≤ n) :
    slot.Htrue i j ≤ Cbin n j :=
  le_trans (slot.Htrue_le_phiDim i j hj) (slot.phiDim_le_Cbin i j hj)

/-- Direct proof of `P3_Core.endpointRoots` from `innerDim_eq`, `outerDim_eq`, and `pair_true`. -/
theorem endpointRoots (slot : SlotHooks K n ι L n2) (i : ι) (r h : ℕ) (hr : r + h = n) :
    (((slot.innerDim i r + slot.outerDim i r : ℕ) : ℝ) +
      ((slot.innerDim i h + slot.outerDim i h : ℕ) : ℝ)) / 2 =
      (Cbin n r : ℝ) - (slot.Htrue i r : ℝ) := by
  have hrle : r ≤ n := by omega
  have hhle : h ≤ n := by omega
  have hsub_r : n - r = h := by omega
  have hsub_h : n - h = r := by omega
  have hin_r := slot.innerDim_eq i r hrle
  have hout_r := slot.outerDim_eq i r hrle
  have hin_h := slot.innerDim_eq i h hhle
  have hout_h := slot.outerDim_eq i h hhle
  rw [hsub_r] at hout_r
  rw [hsub_h] at hout_h
  have hHc : slot.Htrue i h = slot.Htrue i r := by
    rw [← hsub_r]
    exact slot.Htrue_complement i r hrle
  have hCh : Cbin n h = Cbin n r := by
    rw [← hsub_r]
    exact Nat.choose_symm hrle
  unfold Htrue at hHc
  have hnat : (slot.innerDim i r + slot.outerDim i r) + (slot.innerDim i h + slot.outerDim i h) +
      2 * Module.finrank K (slot.Qi i r) = 2 * Cbin n r := by
    omega
  have hreal : ((slot.innerDim i r + slot.outerDim i r : ℕ) : ℝ) +
      ((slot.innerDim i h + slot.outerDim i h : ℕ) : ℝ) +
      2 * (slot.Htrue i r : ℝ) = 2 * (Cbin n r : ℝ) := by
    unfold Htrue
    exact_mod_cast hnat
  linarith

/-- For any evaluation family with surjective `a.π j`, `targetMap a j hj` has rank `C(n, j)^2`. -/
theorem targetMap_finrank_eq (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (j : ℕ) (hj : j ≤ n) (hsur : Function.Surjective (a.π j)) :
    Module.finrank K (LinearMap.range (targetMap a j hj)) = (Cbin n j) ^ 2 := by
  have hrange : LinearMap.range (targetMap a j hj) =
      LinearMap.range (targetMap (ordinary K n ι L n2) j hj) := by
    ext p
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨a.π j x, rfl⟩
    · rintro ⟨f, rfl⟩
      obtain ⟨x, hx⟩ := hsur f
      exact ⟨x, by change diff K n j n hj (a.π j x) (target K n) = _; rw [hx]; rfl⟩
  rw [hrange]
  exact slot.board_rank_eq j hj

/-- Single-parent reading map landing in the true quotient `Qi i j`. -/
noncomputable def readSingle (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (i : ι) (j : ℕ) (hj : j ≤ n) : evalSpace K n a.tagged j →ₗ[K] slot.Qi i j :=
  (slot.readMap i j hj).comp (a.e i j)

/-- Family reading map landing in `(i : ↥E) → Qi i.1 j`. -/
noncomputable def readEval (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) (j : ℕ) (hj : j ≤ n) :
    evalSpace K n a.tagged j →ₗ[K] ((i : ↥E) → slot.Qi i.1 j) where
  toFun x i := slot.readSingle a i.1 j hj x
  map_add' x y := by ext i; exact map_add (slot.readSingle a i.1 j hj) x y
  map_smul' c x := by ext i; exact map_smul (slot.readSingle a i.1 j hj) c x

theorem singleMap_eq_emb_readSingle (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (i : ι) (j : ℕ) (hj : j ≤ n) :
    singleMap a i j hj = (slot.embQi i j hj).comp (slot.readSingle a i j hj) := by
  apply LinearMap.ext
  intro x
  exact (slot.embQi_readMap i j hj (a.e i j x)).symm

theorem ker_singleMap_eq_ker_readSingle (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (i : ι) (j : ℕ) (hj : j ≤ n) :
    LinearMap.ker (singleMap a i j hj) = LinearMap.ker (slot.readSingle a i j hj) := by
  rw [slot.singleMap_eq_emb_readSingle a i j hj]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h
    exact slot.embQi_injective i j hj (by rw [h, map_zero])
  · intro h
    rw [h, map_zero]

theorem ker_evalMap_eq_ker_readEval (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) (j : ℕ) (hj : j ≤ n) :
    LinearMap.ker (evalMap a E j hj) = LinearMap.ker (slot.readEval a E j hj) := by
  ext x
  simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply]
  constructor
  · intro h i
    have hi : singleMap a i.1 j hj x = 0 := h i
    have hker : x ∈ LinearMap.ker (singleMap a i.1 j hj) := hi
    rw [slot.ker_singleMap_eq_ker_readSingle] at hker
    exact hker
  · intro h i
    have hker : x ∈ LinearMap.ker (slot.readSingle a i.1 j hj) := h i
    rw [← slot.ker_singleMap_eq_ker_readSingle] at hker
    exact hker

theorem zRank_eq_readEval_finrank (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) (j : ℕ) (hj : j ≤ n) :
    zRank a E j hj = Module.finrank K (LinearMap.range (slot.readEval a E j hj)) := by
  unfold zRank
  have h1 := LinearMap.finrank_range_add_finrank_ker (evalMap a E j hj)
  have h2 := LinearMap.finrank_range_add_finrank_ker (slot.readEval a E j hj)
  rw [slot.ker_evalMap_eq_ker_readEval a E j hj] at h1
  omega

theorem vInc_eq_readSingle_finrank (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) :
    vInc a E i j hj =
      Module.finrank K (LinearMap.range ((slot.readSingle a i j hj).domRestrict (LinearMap.ker (evalMap a E j hj)))) := by
  unfold vInc
  have h1 := LinearMap.finrank_range_add_finrank_ker ((singleMap a i j hj).domRestrict (LinearMap.ker (evalMap a E j hj)))
  have h2 := LinearMap.finrank_range_add_finrank_ker ((slot.readSingle a i j hj).domRestrict (LinearMap.ker (evalMap a E j hj)))
  have hker : LinearMap.ker ((singleMap a i j hj).domRestrict (LinearMap.ker (evalMap a E j hj))) =
      LinearMap.ker ((slot.readSingle a i j hj).domRestrict (LinearMap.ker (evalMap a E j hj))) := by
    ext ⟨x, hx⟩
    change x ∈ LinearMap.ker (singleMap a i j hj) ↔ x ∈ LinearMap.ker (slot.readSingle a i j hj)
    rw [slot.ker_singleMap_eq_ker_readSingle]
  rw [hker] at h1
  omega

theorem vInc_le_Htrue (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) :
    vInc a E i j hj ≤ slot.Htrue i j := by
  rw [slot.vInc_eq_readSingle_finrank]
  exact Submodule.finrank_le _

theorem bInc_le_vInc (a : EvalFamily K n ι L n2) (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) :
    bInc a E i j hj ≤ vInc a E i j hj := by
  unfold bInc vInc
  have hsub : LinearMap.ker (evalMap a E j hj) ⊓ LinearMap.ker (targetMap a j hj) ≤
      LinearMap.ker (evalMap a E j hj) := inf_le_left
  have hrange :
      LinearMap.range ((singleMap a i j hj).domRestrict
        (LinearMap.ker (evalMap a E j hj) ⊓ LinearMap.ker (targetMap a j hj))) ≤
      LinearMap.range ((singleMap a i j hj).domRestrict (LinearMap.ker (evalMap a E j hj))) := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨x, hsub hx⟩, rfl⟩
  exact Submodule.finrank_mono hrange

theorem bInc_le_Htrue (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) :
    bInc a E i j hj ≤ slot.Htrue i j :=
  le_trans (bInc_le_vInc a E i j hj) (slot.vInc_le_Htrue a E i j hj)

theorem vInc_le_Cbin (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) :
    vInc a E i j hj ≤ Cbin n j :=
  le_trans (slot.vInc_le_Htrue a E i j hj) (slot.Htrue_le_Cbin i j hj)

theorem bInc_le_Cbin (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) :
    bInc a E i j hj ≤ Cbin n j :=
  le_trans (slot.bInc_le_Htrue a E i j hj) (slot.Htrue_le_Cbin i j hj)

theorem zRank_singleton_le_Htrue (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (i : ι) (j : ℕ) (hj : j ≤ n) :
    zRank a {i} j hj ≤ slot.Htrue i j := by
  classical
  have hinc := increment a ∅ i j hj
  have hz0 : zRank a ∅ j hj = 0 := by
    unfold zRank
    have hbot : LinearMap.range (evalMap a ∅ j hj) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro y ⟨x, rfl⟩
      ext ⟨k, hk⟩
      exact absurd hk (Finset.notMem_empty k)
    rw [hbot, finrank_bot]
  have hv := slot.vInc_le_Htrue a ∅ i j hj
  have heq : insert i (∅ : Finset ι) = {i} := rfl
  rw [heq, hz0, zero_add] at hinc
  omega

theorem zRank_le_sum_Htrue (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) (j : ℕ) (hj : j ≤ n) :
    zRank a E j hj ≤ ∑ i ∈ E, slot.Htrue i j := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    have hz0 : zRank a ∅ j hj = 0 := by
      unfold zRank
      have hbot : LinearMap.range (evalMap a ∅ j hj) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro y ⟨x, rfl⟩
        ext ⟨k, hk⟩
        exact absurd hk (Finset.notMem_empty k)
      rw [hbot, finrank_bot]
    simp [hz0]
  | insert i s hi ih =>
    have hinc := (increment a s i j hj).1
    have hv := slot.vInc_le_Htrue a s i j hj
    rw [Finset.sum_insert hi, hinc]
    omega

theorem kRank_le_zRank (a : EvalFamily K n ι L n2) (E : Finset ι) (j : ℕ) (hj : j ≤ n) :
    kRank a E j hj ≤ zRank a E j hj := by
  have h := (contact_eq a E j hj).1
  omega

theorem cRank_le_zRank (a : EvalFamily K n ι L n2) (E : Finset ι) (j : ℕ) (hj : j ≤ n) :
    cRank a E j hj ≤ zRank a E j hj := by
  have h := (contact_eq a E j hj).1
  omega

theorem RRank_add_cRank_eq (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) (j : ℕ) (hj : j ≤ n) (hsur : Function.Surjective (a.π j)) :
    RRank a E j hj + cRank a E j hj = (Cbin n j) ^ 2 := by
  have h := (contact_eq a E j hj).2
  rw [slot.targetMap_finrank_eq a j hj hsur] at h
  exact h

theorem cRank_le_sq_Cbin (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) (j : ℕ) (hj : j ≤ n) (hsur : Function.Surjective (a.π j)) :
    cRank a E j hj ≤ (Cbin n j) ^ 2 := by
  have h := slot.RRank_add_cRank_eq a E j hj hsur
  omega

theorem RRank_le_add_zRank [DecidableEq ι] (slot : SlotHooks K n ι L n2)
    (a : EvalFamily K n ι L n2)
    (D X : Finset ι) (j : ℕ) (hj : j ≤ n) (hsur : Function.Surjective (a.π j)) :
    RRank a D j hj ≤ RRank a (X ∪ D) j hj + zRank a X j hj := by
  have hRD := slot.RRank_add_cRank_eq a D j hj hsur
  have hRXD := slot.RRank_add_cRank_eq a (X ∪ D) j hj hsur
  have hkcD := (contact_eq a D j hj).1
  have hkcXD := (contact_eq a (X ∪ D) j hj).1
  have hmono := (ranks_mono a (Finset.subset_union_right (s₁ := X) (s₂ := D)) j hj).2.1
  have hsub := zRank_subadditive a X D j hj
  omega

theorem cRank_sub_le_RRank [DecidableEq ι] (slot : SlotHooks K n ι L n2)
    (a : EvalFamily K n ι L n2)
    (D X : Finset ι) (j : ℕ) (hj : j ≤ n) (hsur : Function.Surjective (a.π j)) :
    cRank a (X ∪ D) j hj ≤ cRank a D j hj + RRank a D j hj := by
  have hRD := slot.RRank_add_cRank_eq a D j hj hsur
  have hRXD := slot.RRank_add_cRank_eq a (X ∪ D) j hj hsur
  omega

/-- Normalized contact descent along any valid interval `[j, k]`:
`c_k(E) / C_k^2 ≤ c_j(E) / C_j^2`. -/
theorem cRank_descent (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) {j k : ℕ} (hjk : j ≤ k) (hkn : k ≤ n)
    (hvalid : ∀ m, j ≤ m → m ≤ k → a.valid m) (hc : ContactCompatible a) :
    (cRank a E k hkn : ℝ) / ((Cbin n k : ℝ) ^ 2) ≤
      (cRank a E j (le_trans hjk hkn) : ℝ) / ((Cbin n j : ℝ) ^ 2) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hjm ih =>
    have hmn : m ≤ n := by omega
    have hih := ih hmn (fun t ht1 ht2 => hvalid t ht1 (by omega))
    refine le_trans ?_ hih
    have hstep := slot.contactDelete a E (m + 1) ⟨by omega, hkn⟩
      (by simpa using hvalid m hjm (by omega))
      (hvalid (m + 1) (by omega) le_rfl)
      (hc m hkn (hvalid m hjm (by omega)) (hvalid (m + 1) (by omega) le_rfl))
    simp only [Nat.add_sub_cancel] at hstep
    have hbin : Cbin n m * (n - m) = Cbin n (m + 1) * (m + 1) := by
      unfold Cbin
      exact (Nat.choose_succ_right_eq n m).symm
    have hsq : (Cbin n m : ℝ) ^ 2 * ((n - m : ℕ) : ℝ) ^ 2 =
        (Cbin n (m + 1) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hR : (Cbin n m : ℝ) * ((n - m : ℕ) : ℝ) = (Cbin n (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hbin
      calc (Cbin n m : ℝ) ^ 2 * ((n - m : ℕ) : ℝ) ^ 2
          = ((Cbin n m : ℝ) * ((n - m : ℕ) : ℝ)) ^ 2 := by ring
        _ = ((Cbin n (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) ^ 2 := by rw [hR]
        _ = (Cbin n (m + 1) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
    have hCm_pos : (0 : ℝ) < (Cbin n m : ℝ) := by exact_mod_cast Nat.choose_pos hmn
    have hCm1_pos : (0 : ℝ) < (Cbin n (m + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - m by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstepR : ((m + 1 : ℕ) : ℝ) ^ 2 * (cRank a E (m + 1) hkn : ℝ) ≤
        ((n - m : ℕ) : ℝ) ^ 2 * (cRank a E m hmn : ℝ) := by
      have hsub : n - (m + 1) + 1 = n - m := by omega
      rw [hsub] at hstep
      exact_mod_cast hstep
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (((m + 1 : ℕ) : ℝ) ^ 2) * ((cRank a E (m + 1) hkn : ℝ) * (Cbin n m : ℝ) ^ 2) ≤
        (((m + 1 : ℕ) : ℝ) ^ 2) * ((cRank a E m hmn : ℝ) * (Cbin n (m + 1) : ℝ) ^ 2) := by
      calc (((m + 1 : ℕ) : ℝ) ^ 2) * ((cRank a E (m + 1) hkn : ℝ) * (Cbin n m : ℝ) ^ 2)
          = (((m + 1 : ℕ) : ℝ) ^ 2 * (cRank a E (m + 1) hkn : ℝ)) * (Cbin n m : ℝ) ^ 2 := by ring
        _ ≤ (((n - m : ℕ) : ℝ) ^ 2 * (cRank a E m hmn : ℝ)) * (Cbin n m : ℝ) ^ 2 := by gcongr
        _ = (cRank a E m hmn : ℝ) * ((Cbin n m : ℝ) ^ 2 * ((n - m : ℕ) : ℝ) ^ 2) := by ring
        _ = (cRank a E m hmn : ℝ) * ((Cbin n (m + 1) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by rw [hsq]
        _ = (((m + 1 : ℕ) : ℝ) ^ 2) * ((cRank a E m hmn : ℝ) * (Cbin n (m + 1) : ℝ) ^ 2) := by ring
    exact le_of_mul_le_mul_left hmul (by positivity)

/-- Normalized missing-target ascent along any valid interval `[j, k]`:
`R_j(E) / C_j^2 ≤ R_k(E) / C_k^2`. -/
theorem RRank_ascent (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) {j k : ℕ} (hjk : j ≤ k) (hkn : k ≤ n)
    (hvalid : ∀ m, j ≤ m → m ≤ k → a.valid m) (hc : ContactCompatible a)
    (hsurj : Function.Surjective (a.π j)) (hsurk : Function.Surjective (a.π k)) :
    (RRank a E j (le_trans hjk hkn) : ℝ) / ((Cbin n j : ℝ) ^ 2) ≤
      (RRank a E k hkn : ℝ) / ((Cbin n k : ℝ) ^ 2) := by
  have hdesc := slot.cRank_descent a E hjk hkn hvalid hc
  have hRj := slot.RRank_add_cRank_eq a E j (le_trans hjk hkn) hsurj
  have hRk := slot.RRank_add_cRank_eq a E k hkn hsurk
  have hCj_pos : (0 : ℝ) < (Cbin n j : ℝ) ^ 2 := by
    have : 0 < Cbin n j := Nat.choose_pos (le_trans hjk hkn)
    positivity
  have hCk_pos : (0 : ℝ) < (Cbin n k : ℝ) ^ 2 := by
    have : 0 < Cbin n k := Nat.choose_pos hkn
    positivity
  have hRjR : (RRank a E j (le_trans hjk hkn) : ℝ) / ((Cbin n j : ℝ) ^ 2) =
      1 - (cRank a E j (le_trans hjk hkn) : ℝ) / ((Cbin n j : ℝ) ^ 2) := by
    have hEq : (RRank a E j (le_trans hjk hkn) : ℝ) + (cRank a E j (le_trans hjk hkn) : ℝ) =
        (Cbin n j : ℝ) ^ 2 := by exact_mod_cast hRj
    rw [eq_sub_iff_add_eq, ← add_div, hEq, div_self (ne_of_gt hCj_pos)]
  have hRkR : (RRank a E k hkn : ℝ) / ((Cbin n k : ℝ) ^ 2) =
      1 - (cRank a E k hkn : ℝ) / ((Cbin n k : ℝ) ^ 2) := by
    have hEq : (RRank a E k hkn : ℝ) + (cRank a E k hkn : ℝ) = (Cbin n k : ℝ) ^ 2 := by
      exact_mod_cast hRk
    rw [eq_sub_iff_add_eq, ← add_div, hEq, div_self (ne_of_gt hCk_pos)]
  linarith

end SlotHooks

/-! ### `L161` items 2, 3, 5: External `HighData` spaces (no default-valued type fields) -/

/-- Exact actual partition of `D₁` and `H = high ⊔ low` relative to an `IndexOrder ι` at degree `p`. -/
structure ActualPartition (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n) (n2 : 2 ≤ n)
    (a : EvalFamily K n ι L n2) (order : IndexOrder ι) (p : ℕ) (hp : p ≤ n) : Type v where
  D1 : Finset ι
  H : Finset ι
  disj : Disjoint D1 H
  order_D1_H : ∀ x ∈ D1, ∀ y ∈ H, order.enum.symm x < order.enum.symm y
  order_A1_rest : ∀ x ∈ D1 ∪ H, ∀ y, y ∉ D1 ∪ H → order.enum.symm x < order.enum.symm y
  high : Finset ι
  low : Finset ι
  split_union : high ∪ low = H
  split_disj : Disjoint high low
  high_def : ∀ i ∈ H, i ∈ high ↔ Cbin n p < 2 * vInc a (order.beforeEl i) i p hp

/-- External `Lp := ker B_{D₁, p}` (no default-valued type field). -/
noncomputable def highPre {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (D1 : Finset ι) (p : ℕ) (hp : p ≤ n) :
    Submodule K (evalSpace K n a.tagged p) :=
  LinearMap.ker (evalMap a D1 p hp)

/-- External `U := ⊕_{i ∈ high} Φ_{i, p}` in `Type (max u v)`. -/
abbrev highSlotSpace {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (high : Finset ι) (p : ℕ) : Type (max u v) :=
  (i : ↥high) → slot.Phi i.1 p

/-- External `⊕_{i ∈ high} Q_{i, p}` in `Type (max u v)`. -/
abbrev highQuotSpace {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (high : Finset ι) (p : ℕ) : Type (max u v) :=
  (i : ↥high) → slot.Qi i.1 p

/-- External coordinatewise quotient map `ν : U →ₗ[K] ⊕_{i ∈ high} Q_{i, p}`. -/
noncomputable def highNu {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (high : Finset ι) (p : ℕ) :
    highSlotSpace slot high p →ₗ[K] highQuotSpace slot high p where
  toFun u i := slot.quotMap i.1 p (u i)
  map_add' u v := funext fun i => map_add (slot.quotMap i.1 p) (u i) (v i)
  map_smul' c u := funext fun i => map_smul (slot.quotMap i.1 p) c (u i)

theorem highNu_surjective {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (high : Finset ι) (p : ℕ) :
    Function.Surjective (highNu slot high p) := by
  intro q
  classical
  refine ⟨fun i => Classical.choose (slot.quotMap_surjective i.1 p (q i)), ?_⟩
  funext i
  exact Classical.choose_spec (slot.quotMap_surjective i.1 p (q i))

/-- External high evaluation map `E : Lp →ₗ[K] ⊕_{i ∈ high} Q_{i, p}`. -/
noncomputable def highEval {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (D1 high : Finset ι) (p : ℕ) (hp : p ≤ n) :
    highPre a D1 p hp →ₗ[K] highQuotSpace slot high p :=
  (slot.readEval a high p hp).domRestrict (highPre a D1 p hp)

/-- Full tuple space `ι → Hom K n d` in `Type (max u v)`. -/
abbrev TupleSpace (K : Type u) [Field K] (n : ℕ) (ι : Type v) (d : ℕ) : Type (max u v) :=
  ι → Hom K n d

/-- Full tuple evaluation map `tuple_{M, j} : A_j →ₗ[K] (ι → Hom K n (n - j))`. -/
noncomputable def fullTupleMap {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (j : ℕ) (hj : j ≤ n) :
    evalSpace K n a.tagged j →ₗ[K] TupleSpace K n ι (n - j) where
  toFun x i := singleMap a i j hj x
  map_add' x y := funext fun i => map_add (singleMap a i j hj) x y
  map_smul' c x := funext fun i => map_smul (singleMap a i j hj) c x

/-- External image `ν_ℓ(J_phys · ker π)` in `highQuotSpace slot high (p + 2)`. -/
noncomputable def highQuadImage {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (high : Finset ι) (p : ℕ)
    (π : Module.End K (highSlotSpace slot high p)) :
    Submodule K (highQuotSpace slot high (p + 2)) :=
  Submodule.span K
    { y : highQuotSpace slot high (p + 2) |
      ∃ (Q : Op K n 2), Q ∈ J_phys K n n2 ∧
      ∃ (u : highSlotSpace slot high p), u ∈ LinearMap.ker π ∧
        y = fun i => slot.quotMap i.1 (p + 2) (slot.mulPhi i.1 p Q (u i)) }

theorem highQuadImage_finrank_le {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (high : Finset ι) (p : ℕ)
    (π : Module.End K (highSlotSpace slot high p)) :
    Module.finrank K (highQuadImage slot high p π) ≤
      Jstar K n n2 * Module.finrank K (LinearMap.ker π) := by
  classical
  let b := Module.finBasis K (J_phys K n n2)
  let Φ : (Fin (Jstar K n n2) → LinearMap.ker π) →ₗ[K] highQuotSpace slot high (p + 2) :=
    { toFun := fun v =>
        ∑ t : Fin (Jstar K n n2),
          (fun i : ↥high => slot.quotMap i.1 (p + 2) (slot.mulPhi i.1 p (b t).1 ((v t).1 i)))
      map_add' := fun v w => funext fun i => by
        simp only [Finset.sum_apply, Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun c v => funext fun i => by
        simp only [Finset.sum_apply, Pi.smul_apply, Submodule.coe_smul_of_tower, map_smul,
          Finset.smul_sum, RingHom.id_apply] }
  have hle : highQuadImage slot high p π ≤ LinearMap.range Φ := by
    rw [highQuadImage, Submodule.span_le]
    rintro y ⟨Q, hQ, u, hu, rfl⟩
    let Qsub : J_phys K n n2 := ⟨Q, hQ⟩
    let v : Fin (Jstar K n n2) → LinearMap.ker π := fun t => (b.repr Qsub t) • ⟨u, hu⟩
    refine ⟨v, ?_⟩
    funext i
    have hQeq : Q = ∑ t : Fin (Jstar K n n2), (b.repr Qsub t) • (b t).1 := by
      have hsum : (∑ t : Fin (Jstar K n n2), (b.repr Qsub t) • b t : J_phys K n n2) = Qsub :=
        b.sum_repr Qsub
      have hval := congrArg Subtype.val hsum
      rw [Submodule.coe_sum] at hval
      exact hval.symm
    have hΦi : Φ v i = ∑ t : Fin (Jstar K n n2),
        slot.quotMap i.1 (p + 2) (slot.mulPhi i.1 p (b t).1 (((b.repr Qsub t) • u) i)) := by
      simp [Φ, v, Finset.sum_apply]
    rw [hΦi, hQeq, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply]
  have hdom : Module.finrank K (Fin (Jstar K n n2) → LinearMap.ker π) =
      Jstar K n n2 * Module.finrank K (LinearMap.ker π) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  calc Module.finrank K (highQuadImage slot high p π)
      ≤ Module.finrank K (LinearMap.range Φ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank K (Fin (Jstar K n n2) → LinearMap.ker π) :=
        LinearMap.finrank_range_le Φ
    _ = Jstar K n n2 * Module.finrank K (LinearMap.ker π) := hdom

/-- External error tuple space `B.err ≤ TupleSpace K n ι (n - ℓ)` in degree `ℓ = p + 2`. -/
noncomputable def highErr {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (D1 high : Finset ι) (p ℓ : ℕ) (hp : p + 2 = ℓ) (he : 1 ≤ ℓ ∧ ℓ < n)
    (π : Module.End K (highSlotSpace slot high p)) :
    Submodule K (TupleSpace K n ι (n - ℓ)) :=
  Submodule.map (fullTupleMap a ℓ (le_of_lt he.2))
    (LinearMap.ker (evalMap a D1 ℓ (le_of_lt he.2)) ⊓
     LinearMap.ker (targetMap a ℓ (le_of_lt he.2)) ⊓
     Submodule.comap
       ((slot.readEval a high (p + 2) (by omega)).comp (evalSpaceCast hp.symm).toLinearMap)
       (highQuadImage slot high p π))

/-- `L161` item 5: Bundled degree-1 and degree-2 operator actions with commutativity and consistency. -/
structure ActPack (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n2 : 2 ≤ n)
    (a : EvalFamily K n ι L n2) (p ℓ : ℕ) (hp : p + 2 = ℓ) (he : 1 ≤ ℓ ∧ ℓ < n) :
    Type (max u v) where
  μ1_p : Op K n 1 →ₗ[K] (evalSpace K n a.tagged p →ₗ[K] evalSpace K n a.tagged (p + 1))
  μ1_p1 : Op K n 1 →ₗ[K] (evalSpace K n a.tagged (p + 1) →ₗ[K] evalSpace K n a.tagged ℓ)
  μ2 : J_phys K n n2 →ₗ[K] (evalSpace K n a.tagged p →ₗ[K] evalSpace K n a.tagged ℓ)
  compat_p : ∀ f x,
    (∀ i, a.e i (p + 1) (μ1_p f x) = opTransport (by omega) (mulOp K n 1 p f (a.e i p x))) ∧
    a.π (p + 1) (μ1_p f x) = opTransport (by omega) (mulOp K n 1 p f (a.π p x))
  compat_p1 : ∀ f x,
    (∀ i, a.e i ℓ (μ1_p1 f x) = opTransport (by omega) (mulOp K n 1 (p + 1) f (a.e i (p + 1) x))) ∧
    a.π ℓ (μ1_p1 f x) = opTransport (by omega) (mulOp K n 1 (p + 1) f (a.π (p + 1) x))
  compat_2 : ∀ Q x,
    (∀ i, a.e i ℓ (μ2 Q x) = opTransport (by omega) (mulOp K n 2 p Q.1 (a.e i p x))) ∧
    a.π ℓ (μ2 Q x) = opTransport (by omega) (mulOp K n 2 p Q.1 (a.π p x))
  comm : ∀ f g x, μ1_p1 f (μ1_p g x) = μ1_p1 g (μ1_p f x)
  deg2_eq : ∀ (Q : J_phys K n n2) (f g : Op K n 1),
    Q.1 = opTransport (by omega) (mulOp K n 1 1 f g) →
    ∀ x, μ2 Q x = μ1_p1 f (μ1_p g x)
  deg2_lin : ∀ (Q : J_phys K n n2) (c : Cell n × Cell n → K),
    Q.1 = ∑ gc : Cell n × Cell n,
      c gc • opTransport (by omega) (mulOp K n 1 1 (opX K n gc.1) (opX K n gc.2)) →
    ∀ x, μ2 Q x = ∑ gc : Cell n × Cell n,
      c gc • μ1_p1 (opX K n gc.1) (μ1_p (opX K n gc.2) x)

/-- `L161` items 2, 3, 5: `HighData` structure strictly in `Type (max u v)` with zero
default-valued type fields (`U`, `Lp`, `E`, `ν`, `err` are separately computed definitions). -/
structure HighData (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n) (n2 : 2 ≤ n)
    (slot : SlotHooks K n ι L n2)
    (p ℓ : ℕ) (hp : p + 2 = ℓ) (he : 1 ≤ ℓ ∧ ℓ < n)
    (a : EvalFamily K n ι L n2) : Type (max u v) where
  order : IndexOrder ι
  split : ActualPartition K n ι L n2 a order p (by omega)
  valid_p : a.valid p ∧ Function.Surjective (a.π p)
  valid_p1 : a.valid (p + 1) ∧ Function.Surjective (a.π (p + 1))
  valid_ell : a.valid ℓ ∧ Function.Surjective (a.π ℓ)
  π : Module.End K (highSlotSpace slot split.high p)
  Hlift : highSlotSpace slot split.high p →ₗ[K] highPre a split.D1 p (by omega)
  idem : π.comp π = π
  proj : LinearMap.range π =
    Submodule.comap (highNu slot split.high p)
      (LinearMap.range (highEval slot a split.D1 split.high p (by omega)))
  sec : (highEval slot a split.D1 split.high p (by omega)).comp Hlift =
    (highNu slot split.high p).comp π
  actPack : ActPack K n ι L n2 a p ℓ hp he
  rec_p : ∃ R : TupleSpace K n ι (n - p) →ₗ[K] Hom K n (n - p),
    ∀ x, R (fullTupleMap a p (by omega) x) = targetMap a p (by omega) x
  rec_p1 : ∃ R : TupleSpace K n ι (n - (p + 1)) →ₗ[K] Hom K n (n - (p + 1)),
    ∀ x, R (fullTupleMap a (p + 1) (by omega) x) = targetMap a (p + 1) (by omega) x

/-! ### Upstream `P3_Core` growth and board-gap condition bundle (pure named-parameter bundle) -/

/-- Closed-band small-image predicate defining class `S₀` on the two actual unweighted bands
`[s_α, ℓ_α]` (endpoints included). -/
def SmallClosedBand {K : Type u} [Field K] [CharZero K] (n : ℕ)
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (i : ι) : Prop :=
  ∀ (α : ArmT) (j : ℕ), j ∈ insert (endDeg n α) (bandSources n α) →
    (slot.phiDim i j : ℝ) ≤ (n : ℝ) ^ (-(12 : ℝ)) * (Cbin n j : ℝ)

/-- Entrance radical loss `B_i = ∑_α (l_{s_α} + d'_{s_α}) / (2 C_{s_α})` recomputed at `(s₀, s₁)`. -/
noncomputable def entranceLoss {K : Type u} [Field K] [CharZero K] (n : ℕ)
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (i : ι) : ℝ :=
  ∑ α : ArmT,
    ((slot.innerDim i (headDeg n α) + slot.outerDim i (headDeg n α) : ℕ) : ℝ) /
      (2 * (Cbin n (headDeg n α) : ℝ))

/-- Lifted density `x_{i, j, ρ} = (v_{i, j} + ρ_{i, j}) / C_j`. -/
noncomputable def liftedDensity {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) (ρ : RootSide) : ℝ :=
  ((vInc a E i j hj + slot.rootDim i j ρ : ℕ) : ℝ) / (Cbin n j : ℝ)

/-- Lifted density change `δ_{i, j, ρ} = (b_{i, j+2} + ρ_{i, j+2}) / C_{j+2} - (v_{i, j} + ρ_{i, j}) / C_j`. -/
noncomputable def liftedDelta {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2)
    (E : Finset ι) (i : ι) (j : ℕ) (hj : j + 2 ≤ n) (ρ : RootSide) : ℝ :=
  ((bInc a E i (j + 2) hj + slot.rootDim i (j + 2) ρ : ℕ) : ℝ) / (Cbin n (j + 2) : ℝ) -
    liftedDensity slot a E i j (by omega) ρ

/-- Named condition bundle supplying the upstream `P3_Core.growth43` + `P3_Core.rootDelta`
and `F3.witness` + `F3.markDescend` + `P3_Core.markGap` theorems without extra assumptions. -/
structure GrowthAndMarkHooks (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n) (n2 : 2 ≤ n)
    (plan : UpstreamNumericPlan) (slot : SlotHooks K n ι L n2) : Prop where
  growth43_step :
    ∀ (W : TWindowBounds n)
      (_hloc : LocalNumericData plan.c0 plan.C_big plan.remainder plan.N0 n)
      (i : ι), (∀ t, L i t ≠ 0) → 562 * n / 1000 < slot.width i →
      ¬ SmallClosedBand n slot i →
      ∀ (α : ArmT) (j : ℕ) (hj_band : j ∈ bandSources n α)
        (hj2 : j + 2 ≤ n) (E : Finset ι), i ∉ E →
        ∀ (a : EvalFamily K n ι L n2), a.valid j → a.valid (j + 2) →
        ∀ (ρ : RootSide),
          ((n : ℝ) ^ (-(1 : ℝ) / 8) ≤ entranceLoss n slot i →
            - plan.C_big * Real.log (n : ℝ) / (n : ℝ) ≤ liftedDelta slot a E i j hj2 ρ) ∧
          (entranceLoss n slot i < (n : ℝ) ^ (-(1 : ℝ) / 8) →
            muHat (liftedDensity slot a E i j (by omega) ρ) / (2 * (n : ℝ) ^ 2) -
              entranceLoss n slot i / (n : ℝ) ^ 2 ≤ liftedDelta slot a E i j hj2 ρ)
  markGap_apply :
    ∀ (p ℓ : ℕ) (hp : p + 2 = ℓ) (he : 1 ≤ ℓ ∧ ℓ < n)
      (a : EvalFamily K n ι L n2)
      (B : HighData K n ι L n2 slot p ℓ hp he a)
      (_bs : BoardScale n p ℓ)
      (q θ ψ lowSum : ℕ) (Λ : ℝ),
      (∀ i ∈ B.split.high, (∀ t, L i t ≠ 0) ∧ ¬ slot.FullAt (L i)) →
      q = kRank a Finset.univ ℓ (le_of_lt he.2) -
          kRank a (B.split.D1 ∪ B.split.H) ℓ (le_of_lt he.2) →
      θ = ∑ i ∈ B.split.H,
            min (vInc a (B.order.beforeEl i) i p (by omega))
                (Cbin n p - vInc a (B.order.beforeEl i) i p (by omega)) →
      ψ = ∑ i ∈ B.split.H,
            min (bInc a (B.order.beforeEl i) i p (by omega))
                (Cbin n p - bInc a (B.order.beforeEl i) i p (by omega)) →
      lowSum = ∑ i ∈ B.split.low, bInc a (B.order.beforeEl i) i ℓ (le_of_lt he.2) →
      Λ = ((θ + ψ : ℕ) : ℝ) / (Cbin n p : ℝ) + (lowSum : ℝ) / (Cbin n ℓ : ℝ) →
      Module.finrank K (LinearMap.ker B.π) ≤ θ →
      Module.finrank K (highErr slot a B.split.D1 B.split.high p ℓ hp he B.π) ≤
        Jstar K n n2 * θ + lowSum + q →
      ((RRank a B.split.D1 p (by omega) : ℝ) / (Cbin n ℓ : ℝ) ≤
        (L_n_cost n : ℝ) * (Λ + (q : ℝ) / (Cbin n ℓ : ℝ))) ∧
      RRank a (B.split.D1 ∪ B.split.H) p (by omega) ≤ Jstar K n n2 * q

end PermExit1P3C
end
