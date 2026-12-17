module

public import PermPaper4Barriers.DeepOrbit

open Module Matrix MvPolynomial Finset
namespace PermPaper4Barriers.Deep
@[expose] public section
noncomputable section

variable {K J A B E T U G : Type} [Field K] [CharZero K] [Fintype J]
  [AddCommGroup E] [Module K E] [AddCommGroup T] [Module K T] [AddCommGroup U] [Module K U]
  {D n N : ℕ}

/-- Eigenspace bound for the diagonal scaling the first m letters by 2. -/
def BoundedWeights (ρ : E →ₗ[K] E) (r : ℕ) : Prop :=
  Submodule.span K {v | ∃ i ≤ r, ρ v = (2:K)^i • v} = ⊤

omit [CharZero K] in
theorem select {s : Set E} (hs : Submodule.span K s = ⊤) (f : E →ₗ[K] T)
    {v} (hv : f v ≠ 0) : ∃ w ∈ s, f w ≠ 0 := by
  by_contra! h
  have he : Submodule.span K s ≤ LinearMap.ker f :=
    Submodule.span_le.mpr (fun w hw => LinearMap.mem_ker.mpr (h w hw))
  exact hv (LinearMap.mem_ker.mp (he (by rw [hs]; exact Submodule.mem_top)))

theorem distinct_weights {i j : ℕ} {v : E} (hv : v ≠ 0)
    (he : (2:K)^i • v = (2:K)^j • v) : i = j := by
  have h : (2:K)^i = (2:K)^j := smul_left_injective K hv he
  apply Nat.pow_right_injective (a := 2) (by decide)
  exact_mod_cast h

/-- Only individual isotypic-space information is assumed, independently
of any flattening. The two orbit conditions say that the highest-weight
space generates and the dual coordinate observations separate. -/
structure WeightData (ρ : G → E →ₗ[K] E) (τ : G → U →ₗ[K] U) (s : G) (r : ℕ) : Prop where
  bounded : BoundedWeights (ρ s) r
  ceiling : ∀ i v, v ≠ 0 → ρ s v = (2:K)^i • v → i ≤ r
  generates : Submodule.span K {v | ∃ g w, Function.Surjective (τ g) ∧
    ρ s w = (2:K)^r • w ∧ ρ g w = v} = ⊤
  separates : ∀ v, v ≠ 0 → ∃ g, ∃ l : E →ₗ[K] K,
    l (ρ g v) ≠ 0 ∧ ∀ w, l (ρ s w) = (2:K)^r • l w

/-- A nonzero equivariant block forces a partial-sum increment in [0,n].
Specializing the diagonal to 2 avoids algebraic closure and characteristic
polynomials. No combinatorial Pieri decomposition is used. -/
theorem partial_sums {ρ : G → E →ₗ[K] E} {σ : G → T →ₗ[K] T}
    {τ : G → U →ₗ[K] U} {s : G} {r t : ℕ}
    (hx : WeightData ρ τ s r) (hy : WeightData σ τ s t) (hu : BoundedWeights (τ s) n)
    (M : U →ₗ[K] E →ₗ[K] T) (hM : ∀ g b v, σ g (M b v) = M (τ g b) (ρ g v))
    {b : U} {v : E} (hnz : M b v ≠ 0) :
    r ≤ t ∧ t ≤ r+n := by
  constructor
  · obtain ⟨_,⟨g,w,hg,hw,rfl⟩,h⟩ := select hx.generates (M b) hnz
    obtain ⟨u,rfl⟩ := hg b
    rw [← hM] at h
    have hw' : M.flip w u ≠ 0 := by
      intro hz
      change M u w = 0 at hz
      exact h (by rw [hz, map_zero])
    obtain ⟨u',⟨i,_,hi⟩,hi'⟩ := select hu (M.flip w) hw'
    refine (Nat.le_add_left r i).trans (hy.ceiling (i+r) (M u' w) hi' ?_)
    rw [hM, hi, hw, map_smul M, LinearMap.smul_apply, map_smul, smul_smul, pow_add]
  · obtain ⟨g,l,hg,hl⟩ := hy.separates _ hnz
    rw [hM] at hg
    obtain ⟨u,⟨i,hi,hei⟩,hu'⟩ := select hu (l.comp (M.flip (ρ g v))) (v := τ g b) hg
    obtain ⟨w,⟨j,hj,hej⟩,hw⟩ := select hx.bounded (l.comp (M u)) (v := ρ g v) hu'
    have he := hl (M u w)
    rw [hM, hei, hej, map_smul M, LinearMap.smul_apply, map_smul, map_smul, map_smul,
      smul_smul, ← pow_add] at he
    have := distinct_weights (v := l (M u w)) hw he
    omega

/-- Dilation associated to any prefix of the alphabet. -/
def dilation (K : Type) [Field K] [DecidableEq J] (S : Finset J) (ij : J × J) : K :=
  if ij.1 = ij.2 then (2:K)^(if ij.2 ∈ S then 1 else 0 : ℕ) else 0

omit [CharZero K] in
theorem column_dilation [DecidableEq J] (S : Finset J) (j : J) :
    column (dilation K S) j = (2:K)^(if j ∈ S then 1 else 0 : ℕ) • X j := by
  unfold column
  rw [sum_eq_single j]
  · by_cases h : j ∈ S <;> simp [dilation, MvPolynomial.smul_eq_C_mul, h]
  · intro i _ h
    simp [dilation,h]
  · simp

open scoped Pointwise

omit [CharZero K] in
theorem act_bounded [DecidableEq J] (S : Finset J) (n : ℕ) :
    BoundedWeights (act (dilation K S) n) n := by
  let H := homogeneousSubmodule J K n
  apply top_unique
  rw [← Submodule.map_le_map_iff_of_injective H.subtype_injective, Submodule.map_span,
    Submodule.map_top, Submodule.range_subtype]
  have he : H = Submodule.span K ((Set.range (X : J → MvPolynomial J K)) ^ n) := by
    rw [← Submodule.span_pow, ← homogeneousSubmodule_one_eq_span_X, homogeneousSubmodule_one_pow]
  refine he.le.trans (Submodule.span_mono ?_)
  intro p hp
  obtain ⟨f,hf,rfl⟩ := Set.mem_pow_iff_prod.mp hp
  choose a ha using hf
  let k : Fin n → ℕ := fun i => if a i ∈ S then 1 else 0
  have hmem : ∏ i, f i ∈ H := by
    rw [he]
    exact Submodule.subset_span (Set.mem_pow_iff_prod.mpr ⟨f,fun i => ⟨a i,ha i⟩,rfl⟩)
  refine ⟨⟨_,hmem⟩, ⟨∑ i, k i, ?_, ?_⟩, rfl⟩
  · have : ∑ i, k i ≤ ∑ _ : Fin n, (1:ℕ) := by
      exact sum_le_sum (fun i _ => by unfold k; split_ifs <;> omega)
    simpa using this
  · apply Subtype.ext
    change aeval (column (dilation K S)) (∏ i, f i) = (2:K)^(∑ i, k i) • ∏ i, f i
    rw [map_prod, ← prod_pow_eq_pow_sum, ← prod_smul]
    refine prod_congr rfl ?_
    intro i _
    rw [← ha, aeval_X, column_dilation]

section Components

variable {q : ℕ} {V : ↥(partitions q D) → Type}
   [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)]
   {W : ↥(partitions q (D+n)) → Type}
   [∀ x, AddCommGroup (W x)] [∀ x, Module K (W x)]

abbrev Coord (q : ℕ) := Fin (q+2)

/-- Action on a single Cauchy summand, in the given coordinates. -/
def component (e : (A → Piece (Coord q × Coord q) K D) ≃ₗ[K]
    ((x : ↥(partitions q D)) → V x)) (x : ↥(partitions q D))
    (g : Coord q × Coord q → K) : V x →ₗ[K] V x :=
  (LinearMap.proj x).comp ((relabel e g).comp (LinearMap.single K V x))

/-- Isotypic hypotheses on one coordinate-ring component, with no
reference to a flattening, a target decomposition or a rank quotient. -/
structure CauchyWeights (e : (A → Piece (Coord q × Coord q) K D) ≃ₗ[K]
    ((x : ↥(partitions q D)) → V x)) (n : ℕ) : Prop where
  diagonal : ∀ g x y v, x ≠ y → relabel e g (Pi.single x v) y = 0
  weights : ∀ x i, WeightData (component e x) (fun g => act g n)
    (dilation K (Iio i)) (∑ j ∈ Iio i, x.val j)
  weights' : ∀ x i, WeightData (component e x) (fun g => act g n)
    (dilation K (Iic i)) (∑ j ∈ Iic i, x.val j)

omit [CharZero K] in
theorem CauchyWeights.single {e : (A → Piece (Coord q × Coord q) K D) ≃ₗ[K]
    ((x : ↥(partitions q D)) → V x)} (h : CauchyWeights e n)
    (x : ↥(partitions q D)) (g : Coord q × Coord q → K) (v : V x) :
    relabel e g (Pi.single x v) = Pi.single x (component e x g v) := by
  funext y
  by_cases hy : y = x
  · subst y
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hy, h.diagonal _ _ _ _ (Ne.symm hy)]

omit [CharZero K] in
theorem CauchyWeights.proj {e : (A → Piece (Coord q × Coord q) K D) ≃ₗ[K]
    ((x : ↥(partitions q D)) → V x)} (h : CauchyWeights e n)
    (x : ↥(partitions q D)) (g : Coord q × Coord q → K) (v : (y : ↥(partitions q D)) → V y) :
    relabel e g v x = component e x g (v x) := by
  change ((LinearMap.proj x).comp (relabel e g)) v = _
  conv_lhs => rw [← univ_sum_single v, map_sum]
  rw [sum_eq_single x]
  · rfl
  · intro i _ hi
    exact h.diagonal _ _ _ _ hi
  · simp

variable [Fintype A] [Fintype B]

omit [Fintype B] in
/-- Upper Pieri increment for actual nonzero blocks of the amplification,
derived from separate highest-weight hypotheses on the two degrees. -/
theorem increment {e : (A → Piece (Coord q × Coord q) K D) ≃ₗ[K]
    ((x : ↥(partitions q D)) → V x)}
    {f : (B → Piece (Coord q × Coord q) K (D+n)) ≃ₗ[K]
    ((y : ↥(partitions q (D+n))) → W y)}
    (he : CauchyWeights e n) (hf : CauchyWeights f n)
    (M : Piece (Coord q) K n →ₗ[K] Matrix B A K)
    (F : Piece (Coord q) K n) (x : ↥(partitions q D)) (y : ↥(partitions q (D+n))) (v : V x)
    (h : inBlocks D (orbit M) (orbit_hom M) e f F (Pi.single x v) y ≠ 0)
    (i : Coord q) : y.val i ≤ x.val i + n := by
  let U := Piece (Coord q) K n
  let L := inBlocks D (orbit M) (orbit_hom M) e f
  let C : U →ₗ[K] V x →ₗ[K] W y :=
    ((LinearMap.proj y).compRight K).comp (((LinearMap.single K V x).lcomp K _).comp L)
  have happ (u : U) (w : V x) : C u w = L u (Pi.single x w) y := rfl
  have hE (g : Coord q × Coord q → K) (u : U) (w : V x) :
      component f y g (C u w) = C (act g n u) (component e x g w) := by
    rw [happ, happ, ← hf.proj, ← he.single]
    simp only [L, inBlocks_apply, relabel_apply, LinearEquiv.symm_apply_apply]
    exact congrFun (congrArg f (funext (amplify_equivariant M g u (e.symm (Pi.single x w))))) y
  have h₁ := (partial_sums (he.weights x i) (hf.weights y i) (act_bounded _ n)
    C hE (b := F) (v := v) h).1
  have h₂ := (partial_sums (he.weights' x i) (hf.weights' y i) (act_bounded _ n)
    C hE (b := F) (v := v) h).2
  rw [← sum_Iio_add_eq_sum_Iic, ← sum_Iio_add_eq_sum_Iic] at h₂
  omega

end Components

variable [Fintype A] [Fintype B]

/-- The deep-diagram threshold transfer, conditional only on indexed
isotypic data (individual Cauchy dimensions and weights, not a rank estimate
or block-incidence condition). Both actions and the retained operator are
constructed explicitly, with all polynomial and intertwining laws included. -/
theorem cauchy_pruning (q H : ℕ) (hn : 2 ≤ n)
    {M : Piece (Coord q) K n →ₗ[K] Matrix B A K} (hM : M ≠ 0)
    (P : Piece (Coord q) K n) {θ : ℝ} (hθ : 0 ≤ θ) (hlt : θ < ((M P).rank : ℝ)/productRank M) :
    ∀ᶠ D : ℕ in Filter.atTop,
      ∀ (V : ↥(partitions q D) → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)]
        [∀ x, FiniteDimensional K (V x)] (W : ↥(partitions q (D+n)) → Type)
        [∀ y, AddCommGroup (W y)] [∀ y, Module K (W y)]
        (e : (A → Piece (Coord q × Coord q) K D) ≃ₗ[K] ((x : ↥(partitions q D)) → V x))
        (f : (B → Piece (Coord q × Coord q) K (D+n)) ≃ₗ[K] ((y : ↥(partitions q (D+n))) → W y)),
      (∀ x, (finrank K (V x) : ℝ) ≤ Fintype.card A * (weyl x.val)^2) →
      ∀ he : CauchyWeights e n, CauchyWeights f n →
      let test := deletion K (H+2*n+2) V
      let T := prune (inBlocks D (orbit M) (orbit_hom M) e f) test
      let ρ := restricted e test (relabel_stable e he.diagonal)
      let σ := relabel f
      PolyRep ρ D ∧ PolyRep σ (D+n) ∧
      (∀ g F v, σ g (T F v) = T (act g n F) (ρ g v)) ∧
      0 < splitMax T splitForm ∧ θ < quotient T splitForm P ∧
      ∀ b x y v (hx : Separated (H+2*n+2) x.val),
        T b (keptInclusion K V x hx v) y ≠ 0 → ∀ z : ℤ,
        q+2-n < lengths x.val y.val z ∧ H < boxes x.val y.val z := by
  have ht := orbit_pruning q H hn (Fintype.card_fin (q+2)) hM P hθ hlt
  refine ht.mono ?_
  intro D hD V _ _ _ W _ _ e f hdim he hf
  let test := deletion K (H+2*n+2) V
  exact ⟨restricted_poly e test (relabel_stable e he.diagonal), relabel_poly f,
    pruned_equivariant M e f test (relabel_stable e he.diagonal),
    hD V W e f hdim (increment he hf M)⟩

end
end
end PermPaper4Barriers.Deep

