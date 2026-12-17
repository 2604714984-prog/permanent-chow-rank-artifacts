module

public import PermExit1P3C.Core
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

@[expose] public section

namespace PermExit1P3C

open scoped BigOperators Classical
open MvPolynomial

universe u v w x y

/-! ### Finite-dimensional linear algebra: `trueContact`, `contact_eq`, `stepRank`, `perfectRestrict` -/

theorem finrank_range_dualMap_eq {K : Type u} [Field K]
    {U : Type w} {V : Type x} [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (f : U →ₗ[K] V) :
    Module.finrank K (LinearMap.range f.dualMap) = Module.finrank K (LinearMap.range f) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f.dualMap
  have hdual : Module.finrank K (Module.Dual K V) = Module.finrank K V :=
    Subspace.dual_finrank_eq
  let q : V →ₗ[K] V ⧸ LinearMap.range f := (LinearMap.range f).mkQ
  have hker_eq : LinearMap.ker f.dualMap = LinearMap.range q.dualMap := by
    ext φ
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.dualMap_apply']
    constructor
    · intro hφ
      have hle : LinearMap.range f ≤ LinearMap.ker φ := by
        rintro _ ⟨u, rfl⟩
        exact congrArg (fun g => g u) hφ
      refine ⟨(LinearMap.range f).liftQ φ hle, ?_⟩
      ext v
      rfl
    · rintro ⟨ψ, rfl⟩
      ext u
      change ψ (Submodule.Quotient.mk (f u)) = 0
      rw [(Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mpr ⟨u, rfl⟩, map_zero]
  have hq_inj : Function.Injective q.dualMap := by
    intro ψ₁ ψ₂ h
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range f) z
    exact congrArg (fun g => g w) h
  have hker_fin : Module.finrank K (LinearMap.ker f.dualMap) =
      Module.finrank K (V ⧸ LinearMap.range f) := by
    rw [hker_eq, LinearMap.finrank_range_of_inj hq_inj, Subspace.dual_finrank_eq]
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
  omega

theorem range_dualMap_prod {K : Type u} [Field K]
    {U : Type w} {V : Type x} {W : Type y}
    [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (B : U →ₗ[K] V) (C : U →ₗ[K] W) :
    LinearMap.range (B.prod C).dualMap =
      LinearMap.range B.dualMap ⊔ LinearMap.range C.dualMap := by
  ext φ
  simp only [LinearMap.mem_range, Submodule.mem_sup]
  constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨(ψ.comp (LinearMap.inl K V W)).comp B, ⟨ψ.comp (LinearMap.inl K V W), rfl⟩,
      (ψ.comp (LinearMap.inr K V W)).comp C, ⟨ψ.comp (LinearMap.inr K V W), rfl⟩, ?_⟩
    ext u
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.dualMap_apply,
      LinearMap.prod_apply, LinearMap.inl_apply, LinearMap.inr_apply]
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  · rintro ⟨_, ⟨ψ₁, rfl⟩, _, ⟨ψ₂, rfl⟩, rfl⟩
    refine ⟨ψ₁.comp (LinearMap.fst K V W) + ψ₂.comp (LinearMap.snd K V W), ?_⟩
    ext u
    simp

/-- True contact rank identity `dim (range B* ⊓ range C*) + rk (B × C) = rk B + rk C`. -/
theorem trueContact {K : Type u} [Field K]
    {U : Type w} {V : Type x} {W : Type y}
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (B : U →ₗ[K] V) (C : U →ₗ[K] W) :
    Module.finrank K ↥(LinearMap.range B.dualMap ⊓ LinearMap.range C.dualMap) +
        Module.finrank K (LinearMap.range (B.prod C)) =
      Module.finrank K (LinearMap.range B) + Module.finrank K (LinearMap.range C) := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range B.dualMap) (LinearMap.range C.dualMap)
  rw [← range_dualMap_prod B C, finrank_range_dualMap_eq (B.prod C),
    finrank_range_dualMap_eq B, finrank_range_dualMap_eq C] at hsup
  omega

/-- Rank of a restriction to a kernel equals the difference of joint and base ranks. -/
theorem finrank_range_domRestrict_ker {K : Type u} [Field K]
    {U : Type w} {V : Type x} {W : Type y}
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (B : U →ₗ[K] V) (C : U →ₗ[K] W) :
    Module.finrank K (LinearMap.range (B.domRestrict (LinearMap.ker C))) +
        Module.finrank K (LinearMap.range C) =
      Module.finrank K (LinearMap.range (B.prod C)) := by
  have hU := LinearMap.finrank_range_add_finrank_ker (B.prod C)
  have hC := LinearMap.finrank_range_add_finrank_ker C
  have hres := LinearMap.finrank_range_add_finrank_ker (B.domRestrict (LinearMap.ker C))
  have hker_equiv : LinearMap.ker (B.domRestrict (LinearMap.ker C)) ≃ₗ[K]
      LinearMap.ker (B.prod C) :=
    { toFun := fun x => ⟨x.1.1, by
        rw [LinearMap.ker_prod]
        exact ⟨x.2, x.1.2⟩⟩
      invFun := fun x =>
        ⟨⟨x.1, congrArg Prod.snd x.2⟩, congrArg Prod.fst x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hker_eq : Module.finrank K (LinearMap.ker (B.domRestrict (LinearMap.ker C))) =
      Module.finrank K (LinearMap.ker (B.prod C)) :=
    LinearEquiv.finrank_eq hker_equiv
  omega

/-- Contact equations `k + c = z` and `R + c = rk C`. -/
theorem contact_eq_linear {K : Type u} [Field K]
    {U : Type w} {V : Type x} {W : Type y}
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (B : U →ₗ[K] V) (C : U →ₗ[K] W) :
    Module.finrank K (LinearMap.range (B.domRestrict (LinearMap.ker C))) +
        Module.finrank K ↥(LinearMap.range B.dualMap ⊓ LinearMap.range C.dualMap) =
      Module.finrank K (LinearMap.range B) ∧
    Module.finrank K (LinearMap.range (C.domRestrict (LinearMap.ker B))) +
        Module.finrank K ↥(LinearMap.range B.dualMap ⊓ LinearMap.range C.dualMap) =
      Module.finrank K (LinearMap.range C) := by
  have htc := trueContact B C
  have hk := finrank_range_domRestrict_ker B C
  have hR := finrank_range_domRestrict_ker C B
  have hswap : Module.finrank K (LinearMap.range (C.prod B)) =
      Module.finrank K (LinearMap.range (B.prod C)) := by
    let sw : (W × V) ≃ₗ[K] (V × W) := LinearEquiv.prodComm K W V
    have hEq : LinearMap.range (B.prod C) = (LinearMap.range (C.prod B)).map sw.toLinearMap := by
      ext ⟨v, w⟩
      simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.prod_apply]
      constructor
      · rintro ⟨u, hu⟩
        have hv : B u = v := congrArg Prod.fst hu
        have hw : C u = w := congrArg Prod.snd hu
        exact ⟨(w, v), ⟨u, Prod.ext hw hv⟩, rfl⟩
      · rintro ⟨⟨w', v'⟩, ⟨u, hu⟩, hsw⟩
        have hw' : C u = w' := congrArg Prod.fst hu
        have hv' : B u = v' := congrArg Prod.snd hu
        have hv : v' = v := congrArg Prod.fst hsw
        have hw : w' = w := congrArg Prod.snd hsw
        exact ⟨u, Prod.ext (hv'.trans hv) (hw'.trans hw)⟩
    rw [hEq, LinearEquiv.finrank_map_eq]
  omega

/-- Step-rank decomposition on a subspace `S` under a linear projection `π`. -/
theorem stepRank {K : Type u} [Field K]
    {U : Type w} {V : Type x}
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (π : U →ₗ[K] V) (S : Submodule K U) :
    Module.finrank K S =
      Module.finrank K (LinearMap.range (π.domRestrict S)) +
        Module.finrank K ↥(S ⊓ LinearMap.ker π) := by
  have h := LinearMap.finrank_range_add_finrank_ker (π.domRestrict S)
  have hker : LinearMap.ker (π.domRestrict S) ≃ₗ[K] ↥(S ⊓ LinearMap.ker π) :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [LinearEquiv.finrank_eq hker] at h
  omega

/-- Restriction of a perfect pairing `e : U ≃ₗ[K] Dual K V` to submodules `A ≤ U`, `D ≤ V`. -/
noncomputable def restrictPair {K : Type u} [Field K]
    {U : Type w} {V : Type x}
    [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]
    (e : U ≃ₗ[K] Module.Dual K V) (A : Submodule K U) (D : Submodule K V) :
    A →ₗ[K] Module.Dual K D :=
  (D.subtype.dualMap.comp e.toLinearMap).domRestrict A

/-- Dimension bound for a restricted perfect pairing: `dim A + dim D ≤ dim V + rk (restrictPair e A D)`. -/
theorem perfectRestrict {K : Type u} [Field K]
    {U : Type w} {V : Type x}
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (e : U ≃ₗ[K] Module.Dual K V) (A : Submodule K U) (D : Submodule K V) :
    Module.finrank K A + Module.finrank K D ≤
      Module.finrank K V + Module.finrank K (LinearMap.range (restrictPair e A D)) := by
  have hA := LinearMap.finrank_range_add_finrank_ker (restrictPair e A D)
  let emb : LinearMap.ker (restrictPair e A D) →ₗ[K] LinearMap.ker D.subtype.dualMap :=
    { toFun := fun a => ⟨e a.1.1, a.2⟩
      map_add' := fun a b => by apply Subtype.ext; exact map_add e a.1.1 b.1.1
      map_smul' := fun c a => by apply Subtype.ext; exact map_smul e c a.1.1 }
  have hemb_inj : Function.Injective emb := by
    intro a b h
    apply Subtype.ext; apply Subtype.ext
    exact e.injective (congrArg Subtype.val h)
  have hker_le : Module.finrank K (LinearMap.ker (restrictPair e A D)) ≤
      Module.finrank K (LinearMap.ker D.subtype.dualMap) :=
    LinearMap.finrank_le_finrank_of_injective hemb_inj
  have hdualD := LinearMap.finrank_range_add_finrank_ker D.subtype.dualMap
  have hsurD : Function.Surjective D.subtype.dualMap := by
    intro φ
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl D
    let proj : V →ₗ[K] D := Submodule.projectionOnto D C hC
    refine ⟨φ.comp proj, ?_⟩
    ext d
    change φ (proj d.1) = φ d
    have hp : proj d.1 = d := Submodule.projectionOnto_apply_left hC d
    rw [hp]
  have hrangeD : Module.finrank K (LinearMap.range D.subtype.dualMap) = Module.finrank K D := by
    rw [LinearMap.range_eq_top.mpr hsurD, finrank_top, Subspace.dual_finrank_eq]
  have hV : Module.finrank K (Module.Dual K V) = Module.finrank K V :=
    Subspace.dual_finrank_eq
  omega

/-! ### `L161` items 3 & 6: External `evalSpace`, `EvalFamily`, `ordinary`, `T0`, `GridLift`, `marked` -/

/-- Decidable guard `1 ≤ j ∧ j ≤ n` used identically for `evalSpace`, `marked.e`, and `marked.π`. -/
def markedGuard (n j : ℕ) : Bool := decide (1 ≤ j ∧ j ≤ n)

theorem markedGuard_eq_true {n j : ℕ} (h : 1 ≤ j ∧ j ≤ n) : markedGuard n j = true :=
  decide_eq_true h

theorem markedGuard_eq_false {n j : ℕ} (h : ¬ (1 ≤ j ∧ j ≤ n)) : markedGuard n j = false :=
  decide_eq_false h

/-- Auxiliary carrier for the marked branch indexed by the Boolean value of `markedGuard n j`. -/
def markedSpaceAux (K : Type u) [Field K] (n j : ℕ) : Bool → Type u
  | true => Cell n → Op K n (j - 1)
  | false => Fin 0 → K

noncomputable instance instAddCommGroupMarkedSpaceAux (K : Type u) [Field K] (n j : ℕ) :
    (b : Bool) → AddCommGroup (markedSpaceAux K n j b)
  | true => Pi.addCommGroup
  | false => Pi.addCommGroup

noncomputable instance instModuleMarkedSpaceAux (K : Type u) [Field K] (n j : ℕ) :
    (b : Bool) → Module K (markedSpaceAux K n j b)
  | true => Pi.module _ _ _
  | false => Pi.module _ _ _

instance instModuleFiniteMarkedSpaceAux (K : Type u) [Field K] (n j : ℕ) :
    (b : Bool) → Module.Finite K (markedSpaceAux K n j b)
  | true => Module.Finite.pi
  | false => Module.Finite.pi

/-- Linear equivalence unpacking `markedSpaceAux` when the guard evaluates to `true`. -/
noncomputable def markedSpaceAuxEquiv (K : Type u) [Field K] {n j : ℕ} :
    (b : Bool) → b = true → markedSpaceAux K n j b ≃ₗ[K] (Cell n → Op K n (j - 1))
  | true, _ => LinearEquiv.refl K (Cell n → Op K n (j - 1))
  | false, h => Bool.noConfusion h

/-- External carrier type of an evaluation family (strictly in `Type u`, no universe bump,
and no `branch` field). Fixed guard `1 ≤ j ∧ j ≤ n` for `tagged = true`. -/
def evalSpace (K : Type u) [Field K] (n : ℕ) : Bool → ℕ → Type u
  | false, j => Op K n j
  | true, j => markedSpaceAux K n j (markedGuard n j)

noncomputable instance instAddCommGroupEvalSpace (K : Type u) [Field K] (n : ℕ) :
    (tagged : Bool) → (j : ℕ) → AddCommGroup (evalSpace K n tagged j)
  | false, j => instAddCommGroupOp K n j
  | true, j => instAddCommGroupMarkedSpaceAux K n j (markedGuard n j)

noncomputable instance instModuleEvalSpace (K : Type u) [Field K] (n : ℕ) :
    (tagged : Bool) → (j : ℕ) → Module K (evalSpace K n tagged j)
  | false, j => instModuleOp K n j
  | true, j => instModuleMarkedSpaceAux K n j (markedGuard n j)

instance instModuleFiniteEvalSpace (K : Type u) [Field K] (n : ℕ) :
    (tagged : Bool) → (j : ℕ) → Module.Finite K (evalSpace K n tagged j)
  | false, j => instModuleFiniteOp K n j
  | true, j => instModuleFiniteMarkedSpaceAux K n j (markedGuard n j)

/-- Helper casting `evalSpace K n true j` to `Cell n → Op K n (j - 1)` when `1 ≤ j ∧ j ≤ n`. -/
noncomputable def markedEquivTrue (K : Type u) [Field K] {n j : ℕ} (h : 1 ≤ j ∧ j ≤ n) :
    evalSpace K n true j ≃ₗ[K] (Cell n → Op K n (j - 1)) :=
  markedSpaceAuxEquiv K (markedGuard n j) (markedGuard_eq_true h)

/-- Evaluation family structure (strictly in `Type (max u v)`, no `branch` field). -/
structure EvalFamily (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n2 : 2 ≤ n) : Type (max u v) where
  tagged : Bool
  valid : ℕ → Prop
  e : (i : ι) → (j : ℕ) → evalSpace K n tagged j →ₗ[K] Op K n j
  π : (j : ℕ) → evalSpace K n tagged j →ₗ[K] Op K n j
  multQ : ∀ (j : ℕ), j + 2 ≤ n → valid j → valid (j + 2) →
    ∀ Q : Op K n 2, Q ∈ J_phys K n n2 →
      ∃ μ : evalSpace K n tagged j →ₗ[K] evalSpace K n tagged (j + 2),
        ∀ x, (∀ i, e i (j + 2) (μ x) = opTransport (by omega) (mulOp K n 2 j Q (e i j x))) ∧
          π (j + 2) (μ x) = opTransport (by omega) (mulOp K n 2 j Q (π j x))

/-- Ordinary (unmarked) evaluation family. -/
noncomputable def ordinary (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n2 : 2 ≤ n) :
    EvalFamily K n ι L n2 where
  tagged := false
  valid := fun j => j ≤ n
  e := fun _ j => LinearMap.id
  π := fun j => LinearMap.id
  multQ := fun j _ _ _ Q _ =>
    ⟨(opTransport (by omega)).toLinearMap.comp (mulOp K n 2 j Q), fun x =>
      ⟨fun _ => rfl, rfl⟩⟩

/-- First-derivative covering hypothesis `T0`: `Op_1 P ⊆ ∑_i Op_1 F_i`. -/
def T0 (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (hn : 1 ≤ n) : Prop :=
  LinearMap.range ((diff K n 1 n hn).flip (target K n)) ≤
    ⨆ i : ι, LinearMap.range ((diff K n 1 n hn).flip (term K n (L i)))

/-- Chosen first-order grid lift witnessing `∂_g P = ∑_i d_{ig} F_i` for every cell `g`. -/
structure GridLift (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) : Type (max u v) where
  d : ι → Cell n → Op K n 1
  eq : ∀ g : Cell n,
    MvPolynomial.pderiv g (target K n).1 = ∑ i : ι, act K n (d i g).val.1 (term K n (L i)).1

/-- Contract 1/25: `chooseLift`. From `T0 L`, extract a `GridLift L`. -/
theorem chooseLift (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n)
    (cov : T0 K n ι L (by omega)) :
    Nonempty (GridLift K n ι L) := by
  have hn : 1 ≤ n := by omega
  have hdecomp : ∀ (s : Finset ι) (y : Hom K n (n - 1)),
      y ∈ s.sup (fun i => LinearMap.range ((diff K n 1 n hn).flip (term K n (L i)))) →
      ∃ f : ι → Op K n 1, y = ∑ i ∈ s, diff K n 1 n hn (f i) (term K n (L i)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro y hy
      simp only [Finset.sup_empty, Submodule.mem_bot] at hy
      exact ⟨fun _ => 0, by simp [hy]⟩
    · intro a s ha ih y hy
      rw [Finset.sup_insert, Submodule.mem_sup] at hy
      rcases hy with ⟨y₁, ⟨d₁, rfl⟩, y₂, hy₂, rfl⟩
      obtain ⟨f, hf⟩ := ih y₂ hy₂
      refine ⟨fun i => if i = a then d₁ else f i, ?_⟩
      rw [Finset.sum_insert ha]
      simp only [↓reduceIte, hf]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hne : i ≠ a := fun hEq => ha (hEq ▸ hi)
      simp [hne]
  have hex_g : ∀ g : Cell n, ∃ dg : ι → Op K n 1,
      MvPolynomial.pderiv g (target K n).1 = ∑ i : ι, act K n (dg i).val.1 (term K n (L i)).1 := by
    intro g
    have hmem : diff K n 1 n hn (opX K n g) (target K n) ∈
        Finset.univ.sup (fun i : ι => LinearMap.range ((diff K n 1 n hn).flip (term K n (L i)))) := by
      rw [Finset.sup_univ_eq_iSup]
      exact cov ⟨opX K n g, rfl⟩
    obtain ⟨dg, hdg⟩ := hdecomp Finset.univ _ hmem
    refine ⟨dg, ?_⟩
    have hval := congrArg Subtype.val hdg
    rw [diff_val, opX_val, act_X, Submodule.coe_sum] at hval
    exact hval
  choose d hd using hex_g
  exact ⟨⟨fun i g => d g i, fun g => hd g⟩⟩

/-- Contract 2/25: `deleteZeroT`. Restricting to nonzero products preserves `T0` and `GridLift`. -/
theorem deleteZeroT (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n)
    (dLift : GridLift K n ι L) :
    let S : Finset ι := Finset.univ.filter (fun i => term K n (L i) ≠ 0)
    let LS : ↥S → Parent K n := fun i => L i.1
    let dS : GridLift K n ↥S LS :=
      ⟨fun i g => dLift.d i.1 g, fun g => by
        rw [dLift.eq g]
        symm
        rw [Finset.sum_coe_sort S (fun i => act K n (dLift.d i g).val.1 (term K n (L i)).1)]
        refine Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_)
        have hz : term K n (L i) = 0 := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [hz]
        change act K n (dLift.d i g).val.1 (0 : Poly K n) = 0
        exact map_zero _⟩
    T0 K n ↥S LS (by omega) ∧
      (∀ g : Cell n, MvPolynomial.pderiv g (target K n).1 =
        ∑ i : ↥S, act K n (dS.d i g).val.1 (term K n (LS i)).1) ∧
      (∀ i ∈ S, ∀ t : Fin n, L i t ≠ 0) ∧
      S.card ≤ Fintype.card ι := by
  intro S LS dS
  have hn : 1 ≤ n := by omega
  refine ⟨?_, dS.eq, ?_, Finset.card_le_univ S⟩
  · rintro _ ⟨f, rfl⟩
    have hf_eq : f = ∑ g : Cell n, (f.val.1.coeff (Finsupp.single g 1)) • opX K n g := by
      apply Op.ext
      have hlin := (linear K n).apply_symm_apply f.val
      apply Subtype.ext
      rw [Op.val_finset_sum, Submodule.coe_sum]
      conv_lhs => rw [← hlin]
      change ∑ g : Cell n, MvPolynomial.C (f.val.1.coeff (Finsupp.single g 1)) * MvPolynomial.X g = _
      refine Finset.sum_congr rfl (fun g _ => ?_)
      simp [opX_val, MvPolynomial.smul_eq_C_mul]
    rw [hf_eq, map_sum]
    refine Submodule.sum_mem _ (fun g _ => ?_)
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hdiff_eq : (diff K n 1 n hn).flip (target K n) (opX K n g) =
        ∑ i : ↥S, (diff K n 1 n hn).flip (term K n (LS i)) (dS.d i g) := by
      apply Subtype.ext
      change act K n (opX K n g).val.1 (target K n).1 =
        (∑ i : ↥S, diff K n 1 n hn (dS.d i g) (term K n (LS i))).1
      rw [opX_val, act_X, Submodule.coe_sum]
      exact dS.eq g
    rw [hdiff_eq]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    exact Submodule.mem_iSup_of_mem i ⟨dS.d i g, rfl⟩
  · intro i hi
    have hne : term K n (L i) ≠ 0 := (Finset.mem_filter.mp hi).2
    exact (nonzeroProduct K n (L i)).mp hne

/-- Contract 4/25: `marked` (`L161` item 6 compliant: separate `evalSpace`, single guard `1 ≤ j ∧ j ≤ n`,
no `branch` field, true branch uses `j - 1` and cell sums, false branch uses `Fin 0 → K` and zero maps). -/
noncomputable def marked (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n)
    (dLift : GridLift K n ι L) :
    EvalFamily K n ι L (by omega) where
  tagged := true
  valid := fun j => 1 ≤ j ∧ j ≤ n
  e := fun i j =>
    if h : 1 ≤ j ∧ j ≤ n then
      ({ toFun := fun u =>
           ∑ g : Cell n, opTransport (show j - 1 + 1 = j by omega)
             (mulOp K n (j - 1) 1 (u g) (dLift.d i g))
         map_add' := fun u v => by
           simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
         map_smul' := fun c u => by
           simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
             RingHom.id_apply] } : (Cell n → Op K n (j - 1)) →ₗ[K] Op K n j).comp
        (markedEquivTrue K h).toLinearMap
    else 0
  π := fun j =>
    if h : 1 ≤ j ∧ j ≤ n then
      ({ toFun := fun u =>
           ∑ g : Cell n, opTransport (show j - 1 + 1 = j by omega)
             (mulOp K n (j - 1) 1 (u g) (opX K n g))
         map_add' := fun u v => by
           simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
         map_smul' := fun c u => by
           simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
             RingHom.id_apply] } : (Cell n → Op K n (j - 1)) →ₗ[K] Op K n j).comp
        (markedEquivTrue K h).toLinearMap
    else 0
  multQ := fun j hj h h' Q _ => by
    let μ_raw : (Cell n → Op K n (j - 1)) →ₗ[K] (Cell n → Op K n (j + 2 - 1)) :=
      { toFun := fun u g => opTransport (show 2 + (j - 1) = j + 2 - 1 by omega)
          (mulOp K n 2 (j - 1) Q (u g))
        map_add' := fun u v => by ext g; simp [map_add]
        map_smul' := fun c u => by ext g; simp [map_smul] }
    let μ : evalSpace K n true j →ₗ[K] evalSpace K n true (j + 2) :=
      (markedEquivTrue K h').symm.toLinearMap.comp (μ_raw.comp (markedEquivTrue K h).toLinearMap)
    refine ⟨μ, fun x => ?_⟩
    have hE1 : ∀ i, (if h₁ : 1 ≤ j + 2 ∧ j + 2 ≤ n then
        ({ toFun := fun u =>
             ∑ g : Cell n, opTransport (show j + 2 - 1 + 1 = j + 2 by omega)
               (mulOp K n (j + 2 - 1) 1 (u g) (dLift.d i g))
           map_add' := fun u v => by
             simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
           map_smul' := fun c u => by
             simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
               RingHom.id_apply] } : (Cell n → Op K n (j + 2 - 1)) →ₗ[K] Op K n (j + 2)).comp
          (markedEquivTrue K h₁).toLinearMap
        else 0) (μ x) =
        ∑ g : Cell n, opTransport (show j + 2 - 1 + 1 = j + 2 by omega)
          (mulOp K n (j + 2 - 1) 1 (μ_raw (markedEquivTrue K h x) g) (dLift.d i g)) := by
      intro i
      rw [dite_eq_left_of_eq_true (eq_true h')]
      simp [μ]
    have hE0 : ∀ i, (if h₀ : 1 ≤ j ∧ j ≤ n then
        ({ toFun := fun u =>
             ∑ g : Cell n, opTransport (show j - 1 + 1 = j by omega)
               (mulOp K n (j - 1) 1 (u g) (dLift.d i g))
           map_add' := fun u v => by
             simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
           map_smul' := fun c u => by
             simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
               RingHom.id_apply] } : (Cell n → Op K n (j - 1)) →ₗ[K] Op K n j).comp
          (markedEquivTrue K h₀).toLinearMap
        else 0) x =
        ∑ g : Cell n, opTransport (show j - 1 + 1 = j by omega)
          (mulOp K n (j - 1) 1 (markedEquivTrue K h x g) (dLift.d i g)) := by
      intro i
      rw [dite_eq_left_of_eq_true (eq_true h)]
      rfl
    constructor
    · intro i
      rw [hE1 i, hE0 i]
      apply Op.ext; apply Subtype.ext
      rw [opTransport_val, mulOp_val, Op.val_finset_sum, Op.val_finset_sum, Submodule.coe_sum,
        Submodule.coe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      simp only [μ_raw, LinearMap.coe_mk, AddHom.coe_mk, opTransport_val, mulOp_val, mul_assoc]
    · rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h)]
      apply Op.ext; apply Subtype.ext
      change (∑ g : Cell n, opTransport (show j + 2 - 1 + 1 = j + 2 by omega)
          (mulOp K n (j + 2 - 1) 1
            ((markedEquivTrue K h') (μ x) g) (opX K n g))).val.1 =
        (opTransport (show 2 + j = j + 2 by omega)
          (mulOp K n 2 j Q
            (∑ g : Cell n, opTransport (show j - 1 + 1 = j by omega)
              (mulOp K n (j - 1) 1 (markedEquivTrue K h x g) (opX K n g))))).val.1
      rw [opTransport_val, mulOp_val, Op.val_finset_sum, Op.val_finset_sum, Submodule.coe_sum,
        Submodule.coe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      have hmx : (markedEquivTrue K h') (μ x) g =
          opTransport (show 2 + (j - 1) = j + 2 - 1 by omega)
            (mulOp K n 2 (j - 1) Q (markedEquivTrue K h x g)) := by
        simp [μ, μ_raw]
      rw [hmx]
      simp only [opTransport_val, mulOp_val, mul_assoc]

theorem marked_e_true {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n3 : 3 ≤ n}
    (dLift : GridLift K n ι L) {j : ℕ} (h : 1 ≤ j ∧ j ≤ n) (i : ι)
    (w : evalSpace K n true j) :
    (marked K n ι L n3 dLift).e i j w =
      ∑ g : Cell n, opTransport (show j - 1 + 1 = j by omega)
        (mulOp K n (j - 1) 1 ((markedEquivTrue K h) w g) (dLift.d i g)) := by
  change (if h' : 1 ≤ j ∧ j ≤ n then
    ({ toFun := fun u =>
         ∑ g : Cell n, opTransport (show j - 1 + 1 = j by omega)
           (mulOp K n (j - 1) 1 (u g) (dLift.d i g))
       map_add' := fun u v => by
         simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
       map_smul' := fun c u => by
         simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
           RingHom.id_apply] } : (Cell n → Op K n (j - 1)) →ₗ[K] Op K n j).comp
      (markedEquivTrue K h').toLinearMap
    else 0) w = _
  rw [dite_eq_left_of_eq_true (eq_true h)]
  rfl

theorem marked_pi_true {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n3 : 3 ≤ n}
    (dLift : GridLift K n ι L) {j : ℕ} (h : 1 ≤ j ∧ j ≤ n)
    (w : evalSpace K n true j) :
    (marked K n ι L n3 dLift).π j w =
      ∑ g : Cell n, opTransport (show j - 1 + 1 = j by omega)
        (mulOp K n (j - 1) 1 ((markedEquivTrue K h) w g) (opX K n g)) := by
  change (if h' : 1 ≤ j ∧ j ≤ n then
    ({ toFun := fun u =>
         ∑ g : Cell n, opTransport (show j - 1 + 1 = j by omega)
           (mulOp K n (j - 1) 1 (u g) (opX K n g))
       map_add' := fun u v => by
         simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
       map_smul' := fun c u => by
         simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
           RingHom.id_apply] } : (Cell n → Op K n (j - 1)) →ₗ[K] Op K n j).comp
      (markedEquivTrue K h').toLinearMap
    else 0) w = _
  rw [dite_eq_left_of_eq_true (eq_true h)]
  rfl

/-! ### Evaluation maps `evalMap`, `targetMap` and exact ranks `zRank`, `kRank`, `cRank`, `RRank` -/

/-- Family evaluation map `B_{E,j}^α : A_j →ₗ[K] (E → Hom_{n-j})`. -/
noncomputable def evalMap {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (E : Finset ι) (j : ℕ) (hj : j ≤ n) :
    evalSpace K n a.tagged j →ₗ[K] (↥E → Hom K n (n - j)) where
  toFun x i := diff K n j n hj (a.e i.1 j x) (term K n (L i.1))
  map_add' x y := by ext i; simp [map_add]
  map_smul' c x := by ext i; simp [map_smul]

/-- Target evaluation map `C_{P,j}^α : A_j →ₗ[K] Hom_{n-j}`. -/
noncomputable def targetMap {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (j : ℕ) (hj : j ≤ n) :
    evalSpace K n a.tagged j →ₗ[K] Hom K n (n - j) where
  toFun x := diff K n j n hj (a.π j x) (target K n)
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

/-- Rank `z_j(E) = rk(B_{E,j})`. -/
noncomputable def zRank {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (E : Finset ι) (j : ℕ) (hj : j ≤ n) : ℕ :=
  Module.finrank K (LinearMap.range (evalMap a E j hj))

/-- Kernel-restricted rank `k_j(E) = rk(B_{E,j} | ker C_{P,j})`. -/
noncomputable def kRank {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (E : Finset ι) (j : ℕ) (hj : j ≤ n) : ℕ :=
  Module.finrank K (LinearMap.range ((evalMap a E j hj).domRestrict (LinearMap.ker (targetMap a j hj))))

/-- True contact rank `c_j(E) = dim (range B_{E,j}* ⊓ range C_{P,j}*)`. -/
noncomputable def cRank {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (E : Finset ι) (j : ℕ) (hj : j ≤ n) : ℕ :=
  Module.finrank K ↥(LinearMap.range (evalMap a E j hj).dualMap ⊓
    LinearMap.range (targetMap a j hj).dualMap)

/-- Missing target rank `R_j(E) = rk(C_{P,j} | ker B_{E,j})`. -/
noncomputable def RRank {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (E : Finset ι) (j : ℕ) (hj : j ≤ n) : ℕ :=
  Module.finrank K (LinearMap.range ((targetMap a j hj).domRestrict (LinearMap.ker (evalMap a E j hj))))

/-- Single-parent reading map at position `i`. -/
noncomputable def singleMap {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (i : ι) (j : ℕ) (hj : j ≤ n) :
    evalSpace K n a.tagged j →ₗ[K] Hom K n (n - j) where
  toFun x := diff K n j n hj (a.e i j x) (term K n (L i))
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

/-- Unconstrained increment `v_ij(E) = rk(B_{i,j} | ker B_{E,j})`. -/
noncomputable def vInc {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) : ℕ :=
  Module.finrank K (LinearMap.range ((singleMap a i j hj).domRestrict (LinearMap.ker (evalMap a E j hj))))

/-- Target-kernel increment `b_ij(E) = rk(B_{i,j} | ker B_{E,j} ⊓ ker C_{P,j})`. -/
noncomputable def bInc {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) : ℕ :=
  Module.finrank K (LinearMap.range ((singleMap a i j hj).domRestrict
    (LinearMap.ker (evalMap a E j hj) ⊓ LinearMap.ker (targetMap a j hj))))

theorem contact_eq {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (E : Finset ι) (j : ℕ) (hj : j ≤ n) :
    kRank a E j hj + cRank a E j hj = zRank a E j hj ∧
      RRank a E j hj + cRank a E j hj = Module.finrank K (LinearMap.range (targetMap a j hj)) :=
  contact_eq_linear (evalMap a E j hj) (targetMap a j hj)

theorem evalMap_ker_insert {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) :
    LinearMap.ker (evalMap a (insert i E) j hj) =
      LinearMap.ker (evalMap a E j hj) ⊓ LinearMap.ker (singleMap a i j hj) := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_inf, funext_iff]
  constructor
  · intro h
    refine ⟨fun ⟨e, he⟩ => h ⟨e, Finset.mem_insert_of_mem he⟩, h ⟨i, Finset.mem_insert_self i E⟩⟩
  · rintro ⟨hE, hi⟩ ⟨e, he⟩
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact hi
    · exact hE ⟨e, he'⟩

/-- Increment laws on inserting a parent `i`. -/
theorem increment {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) :
    zRank a (insert i E) j hj = zRank a E j hj + vInc a E i j hj ∧
      kRank a (insert i E) j hj = kRank a E j hj + bInc a E i j hj ∧
      cRank a (insert i E) j hj + bInc a E i j hj = cRank a E j hj + vInc a E i j hj ∧
      bInc a E i j hj ≤ vInc a E i j hj := by
  have hz_eq : zRank a (insert i E) j hj = zRank a E j hj + vInc a E i j hj := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (evalMap a (insert i E) j hj)
    have h2 := LinearMap.finrank_range_add_finrank_ker (evalMap a E j hj)
    have h3 := stepRank (singleMap a i j hj) (LinearMap.ker (evalMap a E j hj))
    rw [← evalMap_ker_insert a E i j hj] at h3
    change zRank a (insert i E) j hj + _ = _ at h1
    change zRank a E j hj + _ = _ at h2
    change _ = vInc a E i j hj + _ at h3
    omega
  have hk_eq : kRank a (insert i E) j hj = kRank a E j hj + bInc a E i j hj := by
    let S := LinearMap.ker (targetMap a j hj)
    have h1 := stepRank (evalMap a (insert i E) j hj) S
    have h2 := stepRank (evalMap a E j hj) S
    have h3 := stepRank (singleMap a i j hj) (LinearMap.ker (evalMap a E j hj) ⊓ S)
    have hinf : S ⊓ LinearMap.ker (evalMap a (insert i E) j hj) =
        (LinearMap.ker (evalMap a E j hj) ⊓ S) ⊓ LinearMap.ker (singleMap a i j hj) := by
      rw [evalMap_ker_insert]
      ext x
      simp only [Submodule.mem_inf]
      tauto
    have hcomm : S ⊓ LinearMap.ker (evalMap a E j hj) = LinearMap.ker (evalMap a E j hj) ⊓ S :=
      inf_comm _ _
    rw [hinf] at h1
    rw [hcomm] at h2
    change _ = kRank a (insert i E) j hj + _ at h1
    change _ = kRank a E j hj + _ at h2
    change _ = bInc a E i j hj + _ at h3
    omega
  have hc1 := (contact_eq a (insert i E) j hj).1
  have hc2 := (contact_eq a E j hj).1
  have hbv : bInc a E i j hj ≤ vInc a E i j hj := by
    let inc : ↥(LinearMap.ker (evalMap a E j hj) ⊓ LinearMap.ker (targetMap a j hj)) →ₗ[K]
        ↥(LinearMap.ker (evalMap a E j hj)) :=
      Submodule.inclusion inf_le_left
    have hle : LinearMap.range ((singleMap a i j hj).domRestrict
          (LinearMap.ker (evalMap a E j hj) ⊓ LinearMap.ker (targetMap a j hj))) ≤
        LinearMap.range ((singleMap a i j hj).domRestrict (LinearMap.ker (evalMap a E j hj))) := by
      rintro y ⟨x, rfl⟩
      exact ⟨inc x, rfl⟩
    exact Submodule.finrank_mono hle
  refine ⟨hz_eq, hk_eq, by omega, hbv⟩

/-- Monotonicity of `zRank`, `kRank`, `cRank` and antimonotonicity of `RRank` under subset inclusion. -/
theorem ranks_mono {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) {E F : Finset ι} (hEF : E ⊆ F) (j : ℕ) (hj : j ≤ n) :
    zRank a E j hj ≤ zRank a F j hj ∧
      kRank a E j hj ≤ kRank a F j hj ∧
      cRank a E j hj ≤ cRank a F j hj ∧
      RRank a F j hj ≤ RRank a E j hj := by
  have hker : LinearMap.ker (evalMap a F j hj) ≤ LinearMap.ker (evalMap a E j hj) := by
    intro x hx
    simp only [LinearMap.mem_ker, funext_iff] at hx ⊢
    intro ⟨e, he⟩
    exact hx ⟨e, hEF he⟩
  have hres : LinearMap.range ((targetMap a j hj).domRestrict (LinearMap.ker (evalMap a F j hj))) ≤
      LinearMap.range ((targetMap a j hj).domRestrict (LinearMap.ker (evalMap a E j hj))) := by
    rintro y ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨x, hker hx⟩, rfl⟩
  have hR : RRank a F j hj ≤ RRank a E j hj := Submodule.finrank_mono hres
  have hcE := contact_eq a E j hj
  have hcF := contact_eq a F j hj
  have hz : zRank a E j hj ≤ zRank a F j hj := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (evalMap a E j hj)
    have h2 := LinearMap.finrank_range_add_finrank_ker (evalMap a F j hj)
    have hk_le := Submodule.finrank_mono hker
    change zRank a E j hj + _ = _ at h1
    change zRank a F j hj + _ = _ at h2
    omega
  have hk : kRank a E j hj ≤ kRank a F j hj := by
    have h1 := stepRank (evalMap a E j hj) (LinearMap.ker (targetMap a j hj))
    have h2 := stepRank (evalMap a F j hj) (LinearMap.ker (targetMap a j hj))
    have hinf_le : LinearMap.ker (targetMap a j hj) ⊓ LinearMap.ker (evalMap a F j hj) ≤
        LinearMap.ker (targetMap a j hj) ⊓ LinearMap.ker (evalMap a E j hj) :=
      inf_le_inf_left _ hker
    have hk_le := Submodule.finrank_mono hinf_le
    change _ = kRank a E j hj + _ at h1
    change _ = kRank a F j hj + _ at h2
    omega
  refine ⟨hz, hk, by omega, hR⟩

theorem zRank_subadditive {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (E F : Finset ι) (j : ℕ) (hj : j ≤ n) :
    zRank a (E ∪ F) j hj ≤ zRank a E j hj + zRank a F j hj := by
  have hker : LinearMap.ker (evalMap a (E ∪ F) j hj) =
      LinearMap.ker ((evalMap a E j hj).prod (evalMap a F j hj)) := by
    rw [LinearMap.ker_prod]
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_inf, funext_iff]
    constructor
    · intro h
      exact ⟨fun ⟨e, he⟩ => h ⟨e, Finset.mem_union_left F he⟩,
        fun ⟨f, hf⟩ => h ⟨f, Finset.mem_union_right E hf⟩⟩
    · rintro ⟨hE, hF⟩ ⟨y, hy⟩
      rcases Finset.mem_union.mp hy with hyE | hyF
      · exact hE ⟨y, hyE⟩
      · exact hF ⟨y, hyF⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (evalMap a (E ∪ F) j hj)
  have h2 := LinearMap.finrank_range_add_finrank_ker ((evalMap a E j hj).prod (evalMap a F j hj))
  rw [hker] at h1
  have htc := trueContact (evalMap a E j hj) (evalMap a F j hj)
  change zRank a (E ∪ F) j hj + _ = _ at h1
  change _ + _ = zRank a E j hj + zRank a F j hj at htc
  omega

theorem zRank_empty {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (j : ℕ) (hj : j ≤ n) :
    zRank a ∅ j hj = 0 := by
  unfold zRank
  have hbot : LinearMap.range (evalMap a ∅ j hj) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    ext ⟨i, hi⟩
    exact (Finset.notMem_empty i hi).elim
  rw [hbot, finrank_bot]

theorem kRank_empty {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (j : ℕ) (hj : j ≤ n) :
    kRank a ∅ j hj = 0 := by
  have h := (contact_eq a ∅ j hj).1
  rw [zRank_empty] at h
  omega

/-! ### Degree-0 and degree-1 exact kernel properties (`k_0^0 = 0`, `k_1^0 = k_1^1 = 0`, `zeroContactT`) -/

theorem finrank_op_zero (K : Type u) [Field K] (n : ℕ) :
    Module.finrank K (Op K n 0) = 1 := by
  let e : K ≃ₗ[K] Op K n 0 :=
    { toFun := fun c => c • opOne K n
      invFun := fun a => a.val.1.coeff (0 : Idx n)
      map_add' := fun c d => add_smul c d (opOne K n)
      map_smul' := fun r c => by simp [mul_smul]
      left_inv := fun c => by
        change (c • (opOne K n).val.1).coeff 0 = c
        rw [opOne_val, MvPolynomial.coeff_smul, MvPolynomial.coeff_one]
        simp
      right_inv := fun a => by
        apply Op.ext; apply Subtype.ext
        ext α
        change (a.val.1.coeff 0 • (opOne K n).val.1).coeff α = a.val.1.coeff α
        rw [opOne_val, MvPolynomial.coeff_smul, MvPolynomial.coeff_one, smul_eq_mul]
        by_cases h0 : α = 0
        · subst h0; simp
        · have h0' : (0 : Idx n) ≠ α := Ne.symm h0
          simp only [h0', ↓reduceIte, mul_zero]
          by_contra hnz
          have hdeg : idxDeg α = 0 := (MvPolynomial.mem_homogeneousSubmodule 0 a.val.1).mp a.val.2 (Ne.symm hnz)
          apply h0
          ext g
          have hle : α g ≤ idxDeg α := by
            rw [idxDeg_eq_sum]
            exact Finset.single_le_sum (f := fun y => α y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
          change α g = 0
          omega }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_self]

theorem targetMap_ord_deg0_finrank (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n2 : 2 ≤ n) :
    Module.finrank K (LinearMap.range (targetMap (ordinary K n ι L n2) 0 (Nat.zero_le n))) = 1 := by
  have hinj : Function.Injective (targetMap (ordinary K n ι L n2) 0 (Nat.zero_le n)) := by
    intro a b h
    have hsub : targetMap (ordinary K n ι L n2) 0 (Nat.zero_le n) (a - b) = 0 := by
      rw [map_sub, h, sub_self]
    have hval : act K n (a - b).val.1 (target K n).1 = 0 := congrArg Subtype.val hsub
    have ha : (a - b).val.1 = MvPolynomial.C ((a - b).val.1.coeff 0) := by
      ext α
      rw [MvPolynomial.coeff_C]
      by_cases h0 : α = 0
      · subst h0; simp
      · have h0' : (0 : Idx n) ≠ α := Ne.symm h0
        simp only [h0', ↓reduceIte]
        by_contra hnz
        have hdeg : idxDeg α = 0 := (MvPolynomial.mem_homogeneousSubmodule 0 (a - b).val.1).mp (a - b).val.2 hnz
        apply h0
        ext g
        have hle : α g ≤ idxDeg α := by
          rw [idxDeg_eq_sum]
          exact Finset.single_le_sum (f := fun y => α y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
        change α g = 0
        omega
    rw [ha, MvPolynomial.C_eq_smul_one, map_smul, LinearMap.smul_apply, act_one] at hval
    have hcz : (a - b).val.1.coeff 0 = 0 := by
      rcases smul_eq_zero.mp hval with h0 | ht0
      · exact h0
      · exact (target_ne_zero K n (Subtype.ext ht0)).elim
    apply sub_eq_zero.mp
    apply Op.ext; apply Subtype.ext
    rw [ha, hcz, map_zero]; rfl
  rw [LinearMap.finrank_range_of_inj hinj]
  exact finrank_op_zero K n

theorem kRank_ord_deg0_eq_zero (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n2 : 2 ≤ n) (E : Finset ι) :
    kRank (ordinary K n ι L n2) E 0 (Nat.zero_le n) = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (targetMap (ordinary K n ι L n2) 0 (Nat.zero_le n))
  rw [targetMap_ord_deg0_finrank] at h1
  have hdom : Module.finrank K (evalSpace K n (ordinary K n ι L n2).tagged 0) = 1 :=
    finrank_op_zero K n
  rw [hdom] at h1
  have hker0 : Module.finrank K (LinearMap.ker (targetMap (ordinary K n ι L n2) 0 (Nat.zero_le n))) = 0 := by
    omega
  have hle : kRank (ordinary K n ι L n2) E 0 (Nat.zero_le n) ≤
      Module.finrank K (LinearMap.ker (targetMap (ordinary K n ι L n2) 0 (Nat.zero_le n))) :=
    LinearMap.finrank_range_le _
  omega

/-- Contract 3/25: `zeroContactT`. Exact degree-0 ordinary contact rank. -/
theorem zeroContactT (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n) (E : Finset ι) :
    cRank (ordinary K n ι L (by omega)) E 0 (Nat.zero_le n) =
      if ∃ i ∈ E, term K n (L i) ≠ 0 then 1 else 0 := by
  have n2 : 2 ≤ n := by omega
  have hkc := (contact_eq (ordinary K n ι L n2) E 0 (Nat.zero_le n)).1
  rw [kRank_ord_deg0_eq_zero, zero_add] at hkc
  rw [hkc]
  by_cases hex : ∃ i ∈ E, term K n (L i) ≠ 0
  · simp only [hex, ↓reduceIte]
    rcases hex with ⟨i₀, hi₀, hne⟩
    have hle : zRank (ordinary K n ι L n2) E 0 (Nat.zero_le n) ≤ 1 := by
      unfold zRank
      have hdom : Module.finrank K (evalSpace K n (ordinary K n ι L n2).tagged 0) = 1 :=
        finrank_op_zero K n
      have hrg := LinearMap.finrank_range_le (evalMap (ordinary K n ι L n2) E 0 (Nat.zero_le n))
      omega
    have hpos : 0 < zRank (ordinary K n ι L n2) E 0 (Nat.zero_le n) := by
      unfold zRank
      by_contra hle0
      have hz0 : Module.finrank K (LinearMap.range (evalMap (ordinary K n ι L n2) E 0 (Nat.zero_le n))) = 0 := by
        omega
      have hbot := Submodule.finrank_eq_zero.mp hz0
      have hmem : evalMap (ordinary K n ι L n2) E 0 (Nat.zero_le n) (opOne K n) ∈ (⊥ : Submodule K _) := by
        rw [← hbot]; exact ⟨opOne K n, rfl⟩
      rw [Submodule.mem_bot] at hmem
      have hcoord := congrArg (fun f => (f ⟨i₀, hi₀⟩).1) hmem
      change act K n (opOne K n).val.1 (term K n (L i₀)).1 = 0 at hcoord
      rw [opOne_val, act_one] at hcoord
      exact hne (Subtype.ext hcoord)
    omega
  · simp only [hex, ↓reduceIte]
    push Not at hex
    have hbot : LinearMap.range (evalMap (ordinary K n ι L n2) E 0 (Nat.zero_le n)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨x, rfl⟩
      funext ⟨i, hi⟩
      apply Subtype.ext
      change act K n x.val.1 (term K n (L i)).1 = 0
      rw [hex i hi]
      change act K n x.val.1 0 = 0
      exact map_zero _
    unfold zRank
    rw [hbot, finrank_bot]

/-- First-order injectivity on the permanent: `I^P_1 = 0`, so `diff 1 n · target` is injective. -/
theorem target_deg1_injective (K : Type u) [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective ((diff K n 1 n hn).flip (target K n)) := by
  intro f₁ f₂ hEq
  have h0 : act K n (f₁ - f₂).val.1 (target K n).1 = 0 := by
    have hsub := congrArg Subtype.val (show diff K n 1 n hn (f₁ - f₂) (target K n) = 0 by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]; exact hEq)
    exact hsub
  let c : Cell n → K := fun g => (f₁ - f₂).val.1.coeff (Finsupp.single g 1)
  have hf_eq : (f₁ - f₂).val.1 = ∑ g : Cell n, MvPolynomial.C (c g) * MvPolynomial.X g := by
    have := (linear K n).apply_symm_apply (f₁ - f₂).val
    exact (congrArg Subtype.val this).symm
  rw [hf_eq, map_sum, LinearMap.sum_apply] at h0
  have hc0 : ∀ g : Cell n, c g = 0 := by
    intro g
    let σ : Equiv.Perm (Fin n) := Equiv.swap g.1 g.2
    have hσg : σ g.1 = g.2 := Equiv.swap_apply_left g.1 g.2
    let β : Idx n := permIdx σ - Finsupp.single g 1
    have hle_g : Finsupp.single g 1 ≤ permIdx σ := by
      intro x
      by_cases hx : x = g
      · subst hx
        rw [Finsupp.single_eq_same, permIdx_apply]
        simp [hσg]
      · rw [Finsupp.single_eq_of_ne hx]
        exact Nat.zero_le _
    have hcoeff := congrArg (fun p : Poly K n => p.coeff β) h0
    rw [MvPolynomial.coeff_sum] at hcoeff
    have hsum :
        ∑ h : Cell n, (act K n (MvPolynomial.C (c h) * MvPolynomial.X h) (target K n).1).coeff β =
          c g := by
      rw [Finset.sum_eq_single g]
      · rw [← MvPolynomial.smul_eq_C_mul, map_smul, LinearMap.smul_apply, act_X,
          MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_pderiv]
        have hβg : β g = 0 := by
          simp only [β, Finsupp.tsub_apply, permIdx_apply, hσg, ↓reduceIte, Finsupp.single_eq_same,
            tsub_self]
        rw [hβg, add_comm β, add_tsub_cancel_of_le hle_g, coeff_target_perm]
        simp
      · intro h _ hne
        rw [← MvPolynomial.smul_eq_C_mul, map_smul, LinearMap.smul_apply, act_X,
          MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_pderiv]
        let γ : Idx n := β + Finsupp.single h 1
        have htz : (target K n).1.coeff γ = 0 := by
          change (targetPoly K n).coeff γ = 0
          unfold targetPoly
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero (fun τ _ => ?_)
          rw [prod_X_perm, MvPolynomial.coeff_monomial]
          have hne_idx : permIdx τ ≠ γ := by
            intro hpeq
            have hrow_sum : ∀ r : Fin n, ∑ col : Fin n, permIdx τ (r, col) = 1 := by
              intro r
              rw [Finset.sum_eq_single (τ r)]
              · simp [permIdx_apply]
              · intro col _ hcol; simp [permIdx_apply, hcol]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            have hcol_sum : ∀ col : Fin n, ∑ r : Fin n, permIdx τ (r, col) = 1 := by
              intro col
              rw [Finset.sum_eq_single (τ.symm col)]
              · simp [permIdx_apply]
              · intro r _ hr
                have hne' : col ≠ τ r := fun hEq => hr (by rw [hEq, Equiv.symm_apply_apply])
                simp [permIdx_apply, hne']
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            by_cases hr : h.1 = g.1
            · have hc_ne : h.2 ≠ g.2 := fun hc => hne (Prod.ext hr hc)
              have h1 := hcol_sum g.2
              have h0col : ∑ r : Fin n, γ (r, g.2) = 0 := by
                refine Finset.sum_eq_zero (fun r _ => ?_)
                simp only [γ, Finsupp.add_apply, β, Finsupp.tsub_apply]
                have hsingle_h : Finsupp.single h 1 (r, g.2) = 0 := by
                  refine Finsupp.single_eq_of_ne ?_
                  intro heq
                  exact hc_ne (congrArg Prod.snd heq).symm
                rw [hsingle_h, add_zero]
                by_cases hrg : r = g.1
                · subst hrg
                  have hg_eq : (g.1, g.2) = g := Prod.ext rfl rfl
                  rw [hg_eq, permIdx_apply]
                  simp [hσg]
                · have hne_val : g.2 ≠ σ r := fun hEq => hrg (σ.injective (hEq.symm.trans hσg.symm))
                  rw [permIdx_apply]
                  simp [hne_val]
              rw [hpeq, h0col] at h1
              exact Nat.zero_ne_one h1
            · have h1 := hrow_sum g.1
              have h0row : ∑ col : Fin n, γ (g.1, col) = 0 := by
                refine Finset.sum_eq_zero (fun col _ => ?_)
                simp only [γ, Finsupp.add_apply, β, Finsupp.tsub_apply]
                have hsingle_h : Finsupp.single h 1 (g.1, col) = 0 := by
                  refine Finsupp.single_eq_of_ne ?_
                  intro heq
                  exact hr (congrArg Prod.fst heq).symm
                rw [hsingle_h, add_zero]
                by_cases hcg : col = g.2
                · subst hcg
                  have hg_eq : (g.1, g.2) = g := Prod.ext rfl rfl
                  rw [hg_eq, permIdx_apply]
                  simp [hσg]
                · have hne_val : col ≠ σ g.1 := fun hEq => hcg (hEq.trans hσg)
                  rw [permIdx_apply]
                  simp [hne_val]
              rw [hpeq, h0row] at h1
              exact Nat.zero_ne_one h1
          simp [hne_idx]
        rw [htz]
        simp
      · intro hnot; exact (hnot (Finset.mem_univ g)).elim
    rw [hsum] at hcoeff
    simpa using hcoeff
  apply sub_eq_zero.mp
  apply Op.ext; apply Subtype.ext
  rw [hf_eq]
  simp [hc0]

theorem kRank_ord_deg1_eq_zero (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n2 : 2 ≤ n) (E : Finset ι) :
    kRank (ordinary K n ι L n2) E 1 (by omega) = 0 := by
  have hker : LinearMap.ker (targetMap (ordinary K n ι L n2) 1 (by omega)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (target_deg1_injective K n (by omega))
  have hle : kRank (ordinary K n ι L n2) E 1 (by omega) ≤
      Module.finrank K (LinearMap.ker (targetMap (ordinary K n ι L n2) 1 (by omega))) :=
    LinearMap.finrank_range_le _
  rw [hker, finrank_bot] at hle
  omega

theorem kRank_marked_deg1_eq_zero (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n)
    (dLift : GridLift K n ι L) (E : Finset ι) :
    kRank (marked K n ι L n3 dLift) E 1 (by omega) = 0 := by
  have h1 : 1 ≤ 1 ∧ 1 ≤ n := ⟨le_rfl, by omega⟩
  have hinj_pi : Function.Injective ((marked K n ι L n3 dLift).π 1) := by
    intro u₁ u₂ hEq
    have hsub : (marked K n ι L n3 dLift).π 1 (u₁ - u₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    apply sub_eq_zero.mp
    apply (markedEquivTrue K h1).injective
    have hmap0 : (markedEquivTrue K h1) (0 : evalSpace K n true 1) = 0 := map_zero _
    change (markedEquivTrue K h1) (u₁ - u₂) = (markedEquivTrue K h1) (0 : evalSpace K n true 1)
    rw [hmap0]
    funext g
    set w := markedEquivTrue K h1 (u₁ - u₂)
    have hval : (∑ h : Cell n, (w h).val.1 * MvPolynomial.X h) = 0 := by
      have hv := congrArg (fun a : Op K n 1 => a.val.1)
        ((marked_pi_true dLift h1 (u₁ - u₂)).symm.trans hsub)
      rw [Op.val_finset_sum, Submodule.coe_sum, Op.val_zero, ZeroMemClass.coe_zero] at hv
      simpa only [opTransport_val, mulOp_val, opX_val] using hv
    have hw_c : ∀ h : Cell n, (w h).val.1 = MvPolynomial.C ((w h).val.1.coeff 0) := by
      intro h
      ext α
      rw [MvPolynomial.coeff_C]
      by_cases h0 : α = 0
      · subst h0; simp
      · have h0' : (0 : Idx n) ≠ α := Ne.symm h0
        simp only [h0', ↓reduceIte]
        by_contra hnz
        have hdeg : idxDeg α = 0 := (MvPolynomial.mem_homogeneousSubmodule 0 (w h).val.1).mp (w h).val.2 hnz
        apply h0
        ext x
        have hle : α x ≤ idxDeg α := by
          rw [idxDeg_eq_sum]
          exact Finset.single_le_sum (f := fun y => α y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        change α x = 0
        omega
    have hlin_zero : linearForm K n (fun h => (w h).val.1.coeff 0) = 0 := by
      unfold linearForm
      simpa only [← hw_c] using hval
    have hcoeff0 : (w g).val.1.coeff 0 = 0 := by
      have := congrArg (fun p : Poly K n => p.coeff (Finsupp.single g 1)) hlin_zero
      rw [coeff_linearForm] at this
      simpa using this
    apply Op.ext; apply Subtype.ext
    rw [hw_c g, hcoeff0, map_zero]; rfl
  have hinj_t : Function.Injective (targetMap (marked K n ι L n3 dLift) 1 (by omega)) :=
    (target_deg1_injective K n (by omega)).comp hinj_pi
  have hker : LinearMap.ker (targetMap (marked K n ι L n3 dLift) 1 (by omega)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj_t
  have hle : kRank (marked K n ι L n3 dLift) E 1 (by omega) ≤
      Module.finrank K (LinearMap.ker (targetMap (marked K n ι L n3 dLift) 1 (by omega))) :=
    LinearMap.finrank_range_le _
  rw [hker, finrank_bot] at hle
  omega

/-! ### Contracts 5–8: `recoverOrd21`, `recoverTag21`, `cross22`, `zeroSplitT` -/

/-- Contract 5/25: `recoverOrd21`. Ordinary recovery via Euler's identity for `j < n`, and `R_j^0(M) = 0`. -/
theorem recoverOrd21 (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n)
    (dLift : GridLift K n ι L) (j : ℕ) (hj : j < n) (f : Op K n j) :
    act K n f.val.1 (target K n).1 =
      (((n - j : ℕ) : K)⁻¹) •
        ∑ g : Cell n, MvPolynomial.X g *
          ∑ i : ι, act K n (dLift.d i g).val.1 (act K n f.val.1 (term K n (L i)).1) ∧
    RRank (ordinary K n ι L (by omega)) Finset.univ j (le_of_lt hj) = 0 := by
  have hjle : j ≤ n := le_of_lt hj
  have hrec : ∀ f₀ : Op K n j,
      act K n f₀.val.1 (target K n).1 =
        (((n - j : ℕ) : K)⁻¹) •
          ∑ g : Cell n, MvPolynomial.X g *
            ∑ i : ι, act K n (dLift.d i g).val.1 (act K n f₀.val.1 (term K n (L i)).1) := by
    intro f₀
    have heul := euler K n (n - j) (diff K n j n hjle f₀ (target K n))
    have hnz : ((n - j : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hgrad : ∀ g : Cell n,
        MvPolynomial.pderiv g (diff K n j n hjle f₀ (target K n)).1 =
          ∑ i : ι, act K n (dLift.d i g).val.1 (act K n f₀.val.1 (term K n (L i)).1) := by
      intro g
      rw [diff_val, ← act_X, act_comm, act_X, dLift.eq g, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact act_comm K n f₀.val.1 (dLift.d i g).val.1 (term K n (L i)).1
    simp_rw [hgrad] at heul
    rw [heul, inv_smul_smul₀ hnz, diff_val]
  refine ⟨hrec f, ?_⟩
  unfold RRank
  have hbot : LinearMap.range ((targetMap (ordinary K n ι L (by omega)) j hjle).domRestrict
      (LinearMap.ker (evalMap (ordinary K n ι L (by omega)) Finset.univ j hjle))) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨⟨f₀, hf₀⟩, rfl⟩
    apply Subtype.ext
    change act K n f₀.val.1 (target K n).1 = 0
    rw [hrec f₀]
    have hzero : ∀ i : ι, act K n f₀.val.1 (term K n (L i)).1 = 0 := fun i =>
      congrArg Subtype.val (congrFun hf₀ ⟨i, Finset.mem_univ i⟩)
    simp [hzero]
  rw [hbot, finrank_bot]

/-- Contract 6/25: `recoverTag21`. Marked surjectivity, recovery identity, and `R_j^1(M) = 0`. -/
theorem recoverTag21 (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n)
    (dLift : GridLift K n ι L) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ n)
    (u : evalSpace K n true j) :
    Function.Surjective ((marked K n ι L n3 dLift).π j) ∧
      (∑ i : ι, act K n ((marked K n ι L n3 dLift).e i j u).val.1 (term K n (L i)).1 =
        act K n ((marked K n ι L n3 dLift).π j u).val.1 (target K n).1) ∧
      RRank (marked K n ι L n3 dLift) Finset.univ j hj.2 = 0 := by
  have hrec : ∀ w : evalSpace K n true j,
      ∑ i : ι, act K n ((marked K n ι L n3 dLift).e i j w).val.1 (term K n (L i)).1 =
        act K n ((marked K n ι L n3 dLift).π j w).val.1 (target K n).1 := by
    intro w
    let w' : Cell n → Op K n (j - 1) := markedEquivTrue K hj w
    have he_val : ∀ i : ι,
        ((marked K n ι L n3 dLift).e i j w).val.1 =
          ∑ g : Cell n, (w' g).val.1 * (dLift.d i g).val.1 := by
      intro i
      rw [marked_e_true dLift hj i w, Op.val_finset_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl (fun g _ => by rw [opTransport_val, mulOp_val])
    have hpi_val :
        ((marked K n ι L n3 dLift).π j w).val.1 =
          ∑ g : Cell n, (w' g).val.1 * MvPolynomial.X g := by
      rw [marked_pi_true dLift hj w, Op.val_finset_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl (fun g _ => by rw [opTransport_val, mulOp_val, opX_val])
    simp_rw [he_val, hpi_val, map_sum, LinearMap.sum_apply, act_mul, act_X]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [dLift.eq g, map_sum]
  have hsur : Function.Surjective ((marked K n ι L n3 dLift).π j) := by
    intro a
    have ha : a.val.1.IsHomogeneous j := (MvPolynomial.mem_homogeneousSubmodule j a.val.1).mp a.val.2
    have hmon : ∀ α : Idx n, idxDeg α = j →
        ∃ g : Cell n, ∃ q : Op K n (j - 1),
          (opTransport (show j - 1 + 1 = j by omega) (mulOp K n (j - 1) 1 q (opX K n g))).val.1 =
            MvPolynomial.monomial α 1 := by
      intro α hdeg
      have hex : ∃ g : Cell n, 0 < α g := by
        by_contra hno
        push Not at hno
        have h0 : idxDeg α = 0 := by
          rw [idxDeg_eq_sum]
          exact Finset.sum_eq_zero (fun g _ => Nat.le_zero.mp (hno g))
        omega
      obtain ⟨g, hg⟩ := hex
      have hle : Finsupp.single g 1 ≤ α := by
        intro x
        by_cases hx : x = g
        · subst hx
          rw [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hx]; exact Nat.zero_le _
      have hdeg' : idxDeg (α - Finsupp.single g 1) = j - 1 := by
        rw [idxDeg_tsub hle, hdeg, idxDeg_single]
      refine ⟨g, opMonomial K (α - Finsupp.single g 1) hdeg', ?_⟩
      rw [opTransport_val, mulOp_val, opX_val]
      change MvPolynomial.monomial (α - Finsupp.single g 1) 1 * MvPolynomial.X g = _
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]
    have hmem : ∀ α : Idx n, (hα : α ∈ a.val.1.support) →
        (⟨⟨MvPolynomial.monomial α (a.val.1.coeff α),
          (MvPolynomial.mem_homogeneousSubmodule j _).mpr
            (isHomogeneous_monomial_of_deg α _ (ha (MvPolynomial.mem_support_iff.mp hα)))⟩⟩ :
          Op K n j) ∈ LinearMap.range ((marked K n ι L n3 dLift).π j) := by
      intro α hα
      obtain ⟨g, q, hq⟩ := hmon α (ha (MvPolynomial.mem_support_iff.mp hα))
      let u0 : Cell n → Op K n (j - 1) := fun h => if h = g then a.val.1.coeff α • q else 0
      refine ⟨(markedEquivTrue K hj).symm u0, ?_⟩
      apply Op.ext; apply Subtype.ext
      rw [marked_pi_true dLift hj, LinearEquiv.apply_symm_apply, Op.val_finset_sum,
        Submodule.coe_sum, Finset.sum_eq_single g]
      · simp only [u0, ↓reduceIte, opTransport_val, mulOp_val, Op.val_smul,
          Submodule.coe_smul_of_tower, smul_mul_assoc]
        have hq' : q.val.1 * (opX K n g).val.1 = MvPolynomial.monomial α 1 := by
          simpa only [opTransport_val, mulOp_val] using hq
        rw [hq', MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      · intro h _ hne
        simp [u0, hne]
      · intro hnot; exact (hnot (Finset.mem_univ g)).elim
    have ha_eq : a = ∑ α ∈ a.val.1.support.attach,
        (⟨⟨MvPolynomial.monomial α.1 (a.val.1.coeff α.1),
          (MvPolynomial.mem_homogeneousSubmodule j _).mpr
            (isHomogeneous_monomial_of_deg α.1 _ (ha (MvPolynomial.mem_support_iff.mp α.2)))⟩⟩ :
          Op K n j) := by
      apply Op.ext; apply Subtype.ext
      rw [Op.val_finset_sum, Submodule.coe_sum]
      conv_lhs => rw [a.val.1.as_sum]
      symm
      exact Finset.sum_attach a.val.1.support (fun α => MvPolynomial.monomial α (a.val.1.coeff α))
    rw [ha_eq]
    exact Submodule.sum_mem _ (fun (α : {x // x ∈ a.val.1.support}) _ => hmem α.1 α.2)
  refine ⟨hsur, hrec u, ?_⟩
  unfold RRank
  have hbot : LinearMap.range ((targetMap (marked K n ι L n3 dLift) j hj.2).domRestrict
      (LinearMap.ker (evalMap (marked K n ι L n3 dLift) Finset.univ j hj.2))) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    apply Subtype.ext
    change act K n ((marked K n ι L n3 dLift).π j w).val.1 (target K n).1 = 0
    rw [← hrec w]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    exact congrArg Subtype.val (congrFun hw ⟨i, Finset.mem_univ i⟩)
  rw [hbot, finrank_bot]

/-- The two evaluation families indexed by `ArmT`. -/
noncomputable def armFamily (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n)
    (dLift : GridLift K n ι L) : ArmT → EvalFamily K n ι L (by omega)
  | .ordArm => ordinary K n ι L (by omega)
  | .tagArm => marked K n ι L n3 dLift

/-- Contract 7/25: `cross22`. Duality exchange `R_j^α(E) ≤ c_{n-j}^{other α}(M \ E)` for `1 ≤ j < n`. -/
theorem cross22 (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n) (n3 : 3 ≤ n)
    (dLift : GridLift K n ι L) (E : Finset ι) (j : ℕ) (hj : 1 ≤ j ∧ j < n) (α : ArmT) :
    RRank (armFamily K n ι L n3 dLift α) E j (le_of_lt hj.2) ≤
      cRank (armFamily K n ι L n3 dLift α.other) (Finset.univ \ E) (n - j) (Nat.sub_le n j) := by
  have hjle : j ≤ n := le_of_lt hj.2
  have hnj : 1 ≤ n - j ∧ n - j ≤ n := ⟨by omega, Nat.sub_le n j⟩
  cases α with
  | ordArm =>
    let fam1 := marked K n ι L n3 dLift
    let Bcomp := evalMap fam1 (Finset.univ \ E) (n - j) hnj.2
    let Ccomp := targetMap fam1 (n - j) hnj.2
    let S := LinearMap.range ((targetMap (ordinary K n ι L (by omega)) j hjle).domRestrict
      (LinearMap.ker (evalMap (ordinary K n ι L (by omega)) E j hjle)))
    let T := LinearMap.range Bcomp.dualMap ⊓ LinearMap.range Ccomp.dualMap
    let toDual : Hom K n (n - j) →ₗ[K] Module.Dual K (evalSpace K n true (n - j)) :=
      { toFun := fun q => (actPair K n (n - j)).flip q |>.comp (fam1.π (n - j))
        map_add' := fun q₁ q₂ => by
          ext u
          change actPair K n (n - j) (fam1.π (n - j) u) (q₁ + q₂) =
            actPair K n (n - j) (fam1.π (n - j) u) q₁ + actPair K n (n - j) (fam1.π (n - j) u) q₂
          exact map_add _ q₁ q₂
        map_smul' := fun c q => by
          ext u
          change actPair K n (n - j) (fam1.π (n - j) u) (c • q) =
            c • actPair K n (n - j) (fam1.π (n - j) u) q
          exact map_smul _ c q }
    have hmemT : ∀ q ∈ S, toDual q ∈ T := by
      rintro _ ⟨⟨f, hf⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · let ψ : Module.Dual K (↥(Finset.univ \ E) → Hom K n (n - (n - j))) :=
          { toFun := fun tup => ∑ i : ↥(Finset.univ \ E),
              (act K n f.val.1 (tup i).1).coeff (0 : Idx n)
            map_add' := fun t₁ t₂ => by
              simp only [Pi.add_apply, Submodule.coe_add, map_add, AddMonoidAlgebra.coeff_add,
                Finsupp.add_apply, Finset.sum_add_distrib]
            map_smul' := fun c t => by
              simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, map_smul,
                MvPolynomial.coeff_smul, smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }
        refine ⟨ψ, ?_⟩
        ext u
        change (∑ i : ↥(Finset.univ \ E),
            (act K n f.val.1 (act K n (fam1.e i.1 (n - j) u).val.1 (term K n (L i.1)).1)).coeff 0) =
          (act K n (fam1.π (n - j) u).val.1 (act K n f.val.1 (target K n).1)).coeff 0
        rw [act_comm, ← (recoverTag21 K n ι L n3 dLift (n - j) hnj u).2.1, map_sum,
          MvPolynomial.coeff_sum]
        rw [Finset.sum_coe_sort (Finset.univ \ E)
          (fun i => (act K n f.val.1 (act K n (fam1.e i (n - j) u).val.1 (term K n (L i)).1)).coeff 0)]
        refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
        have hiE : i ∈ E := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi
          exact hi
        rw [act_comm]
        have hf0 : act K n f.val.1 (term K n (L i)).1 = 0 :=
          congrArg Subtype.val (congrFun hf ⟨i, hiE⟩)
        rw [hf0, map_zero (act K n _)]
        change (0 : Poly K n).coeff 0 = 0
        simp
      · let ψC : Module.Dual K (Hom K n (n - (n - j))) :=
          { toFun := fun p => (act K n f.val.1 p.1).coeff (0 : Idx n)
            map_add' := fun p₁ p₂ => by
              simp only [Submodule.coe_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
            map_smul' := fun c p => by
              simp only [Submodule.coe_smul_of_tower, map_smul, MvPolynomial.coeff_smul,
                RingHom.id_apply] }
        refine ⟨ψC, ?_⟩
        ext u
        change (act K n f.val.1 (act K n (fam1.π (n - j) u).val.1 (target K n).1)).coeff 0 =
          (act K n (fam1.π (n - j) u).val.1 (act K n f.val.1 (target K n).1)).coeff 0
        rw [act_comm]
    have hinj : Function.Injective toDual := by
      intro q₁ q₂ hEq
      have h0 : toDual (q₁ - q₂) = 0 := by rw [map_sub, hEq, sub_self]
      apply sub_eq_zero.mp
      refine actPair_right_nondeg K n (n - j) (q₁ - q₂) (fun h => ?_)
      have hsur := (recoverTag21 K n ι L n3 dLift (n - j) hnj (0 : evalSpace K n true (n - j))).1
      obtain ⟨u, rfl⟩ := hsur h
      exact congrArg (fun φ => φ u) h0
    let emb : S →ₗ[K] T :=
      { toFun := fun q => ⟨toDual q.1, hmemT q.1 q.2⟩
        map_add' := fun a b => Subtype.ext (map_add toDual a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul toDual c a.1) }
    have hemb_inj : Function.Injective emb := by
      intro a b h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    exact LinearMap.finrank_le_finrank_of_injective hemb_inj
  | tagArm =>
    let fam1 := marked K n ι L n3 dLift
    let fam0 := ordinary K n ι L (by omega)
    let Bcomp := evalMap fam0 (Finset.univ \ E) (n - j) hnj.2
    let Ccomp := targetMap fam0 (n - j) hnj.2
    let S := LinearMap.range ((targetMap fam1 j hjle).domRestrict
      (LinearMap.ker (evalMap fam1 E j hjle)))
    let T := LinearMap.range Bcomp.dualMap ⊓ LinearMap.range Ccomp.dualMap
    let toDual : Hom K n (n - j) →ₗ[K] Module.Dual K (Op K n (n - j)) :=
      (actPair K n (n - j)).flip
    have hmemT : ∀ q ∈ S, toDual q ∈ T := by
      rintro _ ⟨⟨u, hu⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · let ψ : Module.Dual K (↥(Finset.univ \ E) → Hom K n (n - (n - j))) :=
          { toFun := fun tup => ∑ i : ↥(Finset.univ \ E),
              (act K n (fam1.e i.1 j u).val.1 (tup i).1).coeff (0 : Idx n)
            map_add' := fun t₁ t₂ => by
              simp only [Pi.add_apply, Submodule.coe_add, map_add, AddMonoidAlgebra.coeff_add,
                Finsupp.add_apply, Finset.sum_add_distrib]
            map_smul' := fun c t => by
              simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, map_smul,
                MvPolynomial.coeff_smul, smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }
        refine ⟨ψ, ?_⟩
        ext h
        change (∑ i : ↥(Finset.univ \ E),
            (act K n (fam1.e i.1 j u).val.1 (act K n h.val.1 (term K n (L i.1)).1)).coeff 0) =
          (act K n h.val.1 (act K n (fam1.π j u).val.1 (target K n).1)).coeff 0
        rw [← (recoverTag21 K n ι L n3 dLift j ⟨hj.1, hjle⟩ u).2.1, map_sum,
          MvPolynomial.coeff_sum]
        rw [Finset.sum_coe_sort (Finset.univ \ E)
          (fun i => (act K n (fam1.e i j u).val.1 (act K n h.val.1 (term K n (L i)).1)).coeff 0)]
        have hcomm_sum :
            ∑ i ∈ (Finset.univ : Finset ι),
                (act K n h.val.1 (act K n (fam1.e i j u).val.1 (term K n (L i)).1)).coeff 0 =
              ∑ i ∈ (Finset.univ : Finset ι),
                (act K n (fam1.e i j u).val.1 (act K n h.val.1 (term K n (L i)).1)).coeff 0 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [act_comm]
        rw [hcomm_sum]
        refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
        have hiE : i ∈ E := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi
          exact hi
        rw [act_comm]
        have hu0 : act K n (fam1.e i j u).val.1 (term K n (L i)).1 = 0 :=
          congrArg Subtype.val (congrFun hu ⟨i, hiE⟩)
        rw [hu0, map_zero (act K n _)]
        change (0 : Poly K n).coeff 0 = 0
        simp
      · let ψC : Module.Dual K (Hom K n (n - (n - j))) :=
          { toFun := fun p => (act K n (fam1.π j u).val.1 p.1).coeff (0 : Idx n)
            map_add' := fun p₁ p₂ => by
              simp only [Submodule.coe_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
            map_smul' := fun c p => by
              simp only [Submodule.coe_smul_of_tower, map_smul, MvPolynomial.coeff_smul,
                RingHom.id_apply] }
        refine ⟨ψC, ?_⟩
        ext h
        change (act K n (fam1.π j u).val.1 (act K n h.val.1 (target K n).1)).coeff 0 =
          (act K n h.val.1 (act K n (fam1.π j u).val.1 (target K n).1)).coeff 0
        rw [act_comm]
    have hinj : Function.Injective toDual := by
      intro q₁ q₂ hEq
      have h0 : toDual (q₁ - q₂) = 0 := by rw [map_sub, hEq, sub_self]
      exact sub_eq_zero.mp (actPair_right_nondeg K n (n - j) (q₁ - q₂) (fun h =>
        congrArg (fun φ => φ h) h0))
    let emb : S →ₗ[K] T :=
      { toFun := fun q => ⟨toDual q.1, hmemT q.1 q.2⟩
        map_add' := fun a b => Subtype.ext (map_add toDual a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul toDual c a.1) }
    have hemb_inj : Function.Injective emb := by
      intro a b h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    exact LinearMap.finrank_le_finrank_of_injective hemb_inj

/-- Contract 8/25: `zeroSplitT`. Nonzero-support degree-0 ordinary split and marked top contact. -/
theorem zeroSplitT (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n)
    (nz : ∀ i : ι, ∀ t : Fin n, L i t ≠ 0) (dLift : GridLift K n ι L) (E : Finset ι) :
    (E.Nonempty → RRank (ordinary K n ι L (by omega)) E 0 (Nat.zero_le n) = 0) ∧
      (E = ∅ →
        RRank (ordinary K n ι L (by omega)) E 0 (Nat.zero_le n) = 1 ∧
        cRank (marked K n ι L n3 dLift) Finset.univ n le_rfl = 1) := by
  have n2 : 2 ≤ n := by omega
  have hRc := (contact_eq (ordinary K n ι L n2) E 0 (Nat.zero_le n)).2
  rw [targetMap_ord_deg0_finrank] at hRc
  have hzc := zeroContactT K n ι L n3 E
  constructor
  · intro hne
    rcases hne with ⟨i, hi⟩
    have hex : ∃ i ∈ E, term K n (L i) ≠ 0 :=
      ⟨i, hi, (nonzeroProduct K n (L i)).mpr (nz i)⟩
    simp only [hex, ↓reduceIte] at hzc
    omega
  · intro hempty
    subst hempty
    have hnot : ¬ ∃ i ∈ (∅ : Finset ι), term K n (L i) ≠ 0 := by simp
    simp only [hnot, ↓reduceIte] at hzc
    refine ⟨by omega, ?_⟩
    have hrec := recoverTag21 K n ι L n3 dLift n ⟨by omega, le_rfl⟩ (0 : evalSpace K n true n)
    have hRc1 := (contact_eq (marked K n ι L n3 dLift) Finset.univ n le_rfl).2
    rw [hrec.2.2, zero_add] at hRc1
    rw [hRc1]
    have hcod_eq : Hom K n (n - n) ≃ₗ[K] Hom K n 0 :=
      LinearEquiv.ofEq _ _ (by rw [Nat.sub_self])
    have hcod : Module.finrank K (Hom K n (n - n)) = 1 := by
      rw [LinearEquiv.finrank_eq hcod_eq, ← LinearEquiv.finrank_eq (opToHom K n 0), finrank_op_zero]
    have hle : Module.finrank K (LinearMap.range (targetMap (marked K n ι L n3 dLift) n le_rfl)) ≤ 1 := by
      rw [← hcod]
      exact Submodule.finrank_le _
    have hpos : 0 < Module.finrank K (LinearMap.range (targetMap (marked K n ι L n3 dLift) n le_rfl)) := by
      by_contra hle0
      have hz0 : Module.finrank K (LinearMap.range (targetMap (marked K n ι L n3 dLift) n le_rfl)) = 0 := by
        omega
      have hbot := Submodule.finrank_eq_zero.mp hz0
      have hdeg_perm : idxDeg (permIdx (1 : Equiv.Perm (Fin n))) = n := by
        rw [idxDeg_eq_sum]
        have hsum : ∑ g : Cell n, permIdx (1 : Equiv.Perm (Fin n)) g =
            ∑ a : Fin n, ∑ b : Fin n, permIdx (1 : Equiv.Perm (Fin n)) (a, b) :=
          Fintype.sum_prod_type _
        rw [hsum]
        have hrow : ∀ a : Fin n, ∑ b : Fin n, permIdx (1 : Equiv.Perm (Fin n)) (a, b) = 1 := by
          intro a
          rw [Finset.sum_eq_single a]
          · rw [permIdx_apply]; simp
          · intro b _ hb; rw [permIdx_apply]; simp [hb]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp [hrow]
      let ftop : Op K n n := opMonomial K (permIdx (1 : Equiv.Perm (Fin n))) hdeg_perm
      obtain ⟨u, hu⟩ := hrec.1 ftop
      have hmem : targetMap (marked K n ι L n3 dLift) n le_rfl u ∈ (⊥ : Submodule K _) := by
        rw [← hbot]; exact ⟨u, rfl⟩
      rw [Submodule.mem_bot] at hmem
      have hact0 : act K n ftop.val.1 (target K n).1 = 0 := by
        have hv := congrArg Subtype.val hmem
        change act K n ((marked K n ι L n3 dLift).π n u).val.1 (target K n).1 = 0 at hv
        rwa [hu] at hv
      have hcoeff0 := congrArg (fun p : Poly K n => p.coeff (0 : Idx n)) hact0
      have hnz : (act K n ftop.val.1 (target K n).1).coeff (0 : Idx n) ≠ 0 := by
        change (act K n (MvPolynomial.monomial (permIdx (1 : Equiv.Perm (Fin n))) 1)
          (target K n).1).coeff 0 ≠ 0
        rw [(target K n).1.as_sum, map_sum, MvPolynomial.coeff_sum]
        have hmem_p : permIdx (1 : Equiv.Perm (Fin n)) ∈ (target K n).1.support := by
          rw [MvPolynomial.mem_support_iff, coeff_target_perm]
          exact one_ne_zero
        rw [Finset.sum_eq_single (permIdx (1 : Equiv.Perm (Fin n)))]
        · rw [act_monomial]
          simp only [le_rfl, ↓reduceIte, one_mul, tsub_self, MvPolynomial.coeff_monomial,
            coeff_target_perm]
          exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (fallCoeff_self_pos _))
        · intro β _ hne
          rw [act_monomial]
          split_ifs with hleβ
          · rw [MvPolynomial.coeff_monomial]
            have hne0 : β - permIdx (1 : Equiv.Perm (Fin n)) ≠ 0 := by
              intro hz
              exact hne (le_antisymm (tsub_eq_zero_iff_le.mp hz) hleβ)
            simp [hne0]
          · simp
        · intro hnot; exact (hnot hmem_p).elim
      exact hnz (by simpa using hcoeff0)
    omega

end PermExit1P3C

end
