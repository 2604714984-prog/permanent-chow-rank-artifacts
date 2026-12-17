module

public import PermPaper4Barriers.Deep
public import PermPaper4Barriers.BandLinear
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset

open Module Matrix MvPolynomial Finset
namespace PermPaper4Barriers.Deep
@[expose] public section
noncomputable section

variable {K I A B : Type} [Field K] [Fintype I] [Fintype A] [Fintype B]
  {D n N : ℕ}

/-- Coordinate ring component in degree D. -/
abbrev Piece (I K : Type) [Field K] (D : ℕ) := ↥(homogeneousSubmodule I K D)

local instance piece_finite : Module.Finite K (Piece I K D) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg I K D)

/-- Monomial count with all N² variables. -/
theorem piece_finrank (K : Type) [Field K] (D : ℕ) (hN : 1 ≤ N) (hI : Fintype.card I = N^2) :
    finrank K (Piece I K D) = hilbert N D := by
  classical
  let ι := {d : I →₀ ℕ | Finsupp.degree d = D}
  let e : Sym I D ≃ ↥ι := Sym.equivNatSum I D
  let _ := Fintype.ofEquiv (Sym I D) e
  unfold Piece
  rw [homogeneousSubmodule_eq_finsupp_supported]
  change finrank K (restrictSupport K ι) = _
  rw [finrank_eq_card_basis (basisRestrictSupport K ι), ← Fintype.card_congr e,
    Sym.card_sym_eq_choose, hI]
  have hp : 1 ≤ N^2 := by exact Nat.one_le_pow _ N hN
  rw [show N^2+D-1 = D+(N^2-1) by omega, Nat.choose_symm_add]
  rfl

/-- Multiplication by a homogeneous polynomial matrix, retaining the entire
symmetric-power endpoints of degrees D and D+n. -/
def amplify (D : ℕ) (M : Matrix B A (MvPolynomial I K))
    (h : ∀ b a, (M b a).IsHomogeneous n) :
    (A → Piece I K D) →ₗ[K] (B → Piece I K (D+n)) where
  toFun x b := ⟨(M *ᵥ fun i => (x i).val) b, by
    rw [mem_homogeneousSubmodule, add_comm]
    exact IsHomogeneous.sum _ _ _ (fun i _ =>
      (h b i).mul ((mem_homogeneousSubmodule D _).mp (x i).property))⟩
  map_add' x y := by
    funext b
    apply Subtype.ext
    exact congrFun (mulVec_add M (fun i => (x i).val) (fun i => (y i).val)) b
  map_smul' c x := by
    funext b
    apply Subtype.ext
    exact congrFun (mulVec_smul M c (fun i => (x i).val)) b

omit [Fintype I] [Fintype B] in
theorem amplify_apply (D : ℕ) (M : Matrix B A (MvPolynomial I K))
    (h : ∀ b a, (M b a).IsHomogeneous n) (x : A → Piece I K D) (b : B) :
    (amplify D M h x b).val = (M *ᵥ fun i => (x i).val) b := rfl

theorem amplify_lower (D : ℕ) (M : Matrix B A (MvPolynomial I K))
    (h : ∀ b a, (M b a).IsHomogeneous n) (g : I → K) :
    (M.map (eval g)).rank * finrank K (Piece I K D) ≤
      finrank K (LinearMap.range (amplify D M h)) := by
  classical
  obtain ⟨r,c,hc,hm⟩ := Band.minor (M.map (eval g))
  have hp : (M.submatrix r c).det ≠ 0 := by
    intro he
    have := congrArg (eval g) he
    rw [RingHom.map_det, map_zero] at this
    exact hm this
  let F := amplify D (M.submatrix id c) (fun b a => h b (c a))
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have he : M.submatrix r c *ᵥ (fun i => (x i).val) = 0 := by
      funext i
      exact congrArg Subtype.val (congrFun hx (r i))
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hp he
    funext i
    exact Subtype.ext (congrFun hz i)
  have hle : LinearMap.range F ≤ LinearMap.range (amplify D M h) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨Function.extend c x 0, ?_⟩
    funext b
    apply Subtype.ext
    dsimp only [F, amplify_apply, mulVec, dotProduct, submatrix_apply, id_eq]
    symm
    refine Fintype.sum_of_injective c hc _ _ ?_ ?_
    · intro a ha
      rw [Function.extend_apply' _ _ _ ha]
      simp
    · intro i
      rw [hc.extend_apply]
      rfl
  have he := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj inj, finrank_pi_fintype] at he
  simpa using he

/-- A maximal specialization provides a fixed row projection that is
injective on the entire polynomial image. This avoids a fraction-field
base-change argument. -/
theorem amplify_upper [Infinite K] (D : ℕ) (M : Matrix B A (MvPolynomial I K))
    (h : ∀ b a, (M b a).IsHomogeneous n) {R : ℕ}
    (hr : ∀ g, (M.map (eval g)).rank ≤ R) :
    finrank K (LinearMap.range (amplify D M h)) ≤ R * finrank K (Piece I K (D+n)) := by
  classical
  let ranks := fun g => (M.map (eval g)).rank
  have hb : BddAbove (Set.range ranks) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨g,rfl⟩
    exact hr g
  obtain ⟨g, hg⟩ := Nat.sSup_mem (Set.range_nonempty ranks) hb
  have hmax (t) : (M.map (eval t)).rank ≤ (M.map (eval g)).rank := by
    exact (le_csSup hb (Set.mem_range_self t)).trans_eq hg.symm
  obtain ⟨r,c,_,hm⟩ := Band.minor (M.map (eval g))
  let p := (M.submatrix r c).det
  have hp : p ≠ 0 := by
    intro he
    have := congrArg (eval g) he
    unfold p at this
    rw [RingHom.map_det, map_zero] at this
    exact hm this
  let F := amplify D M h
  let T : (LinearMap.range F) →ₗ[K] (Fin (M.map (eval g)).rank → Piece I K (D+n)) :=
    LinearMap.pi (fun i => (LinearMap.proj (r i)).comp (LinearMap.range F).subtype)
  have hj0 : ∀ v, T v = 0 → v = 0 := by
    rintro ⟨_, x, rfl⟩ hx
    have hzero (i) : (F x (r i)).val = 0 := congrArg Subtype.val (congrFun hx i)
    apply Subtype.ext
    funext b
    apply Subtype.ext
    change (F x b).val = 0
    suffices he : p * (F x b).val = 0 from (mul_eq_zero.mp he).resolve_left hp
    apply MvPolynomial.funext
    intro t
    rw [map_mul, map_zero]
    by_cases he : eval t p = 0
    · rw [he, zero_mul]
    unfold p at he
    rw [RingHom.map_det] at he
    have hd : ((M.map (eval t)).submatrix r c).det ≠ 0 := he
    have hs := Band.skeleton (M.map (eval t)) r c hd (by rw [Fintype.card_fin]; exact hmax t)
    have heval (j) : eval t (F x j).val =
        ((M.map (eval t)) *ᵥ fun a => eval t (x a).val) j := by
      exact RingHom.map_mulVec _ _ _ _
    have hsub : (M.map (eval t)).submatrix r id *ᵥ (fun a => eval t (x a).val) = 0 := by
      funext i
      exact (heval (r i)).symm.trans ((congrArg (eval t) (hzero i)).trans (map_zero _))
    rw [heval, hs, ← mulVec_mulVec, hsub, mulVec_zero]
    simp
  have hj : Function.Injective T := by
    intro x y hxy
    exact sub_eq_zero.mp (hj0 _ (by rw [map_sub, hxy, sub_self]))
  have he := LinearMap.finrank_le_finrank_of_injective hj
  rw [finrank_pi_fintype] at he
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at he
  exact he.trans (Nat.mul_le_mul_right _ (hr g))

variable {U ι : Type} [AddCommGroup U] [Module K U]

/-- Simultaneous amplification, linear in the input to the flattening. -/
def amplifyFamily (D : ℕ) (M : U →ₗ[K] Matrix B A (MvPolynomial I K))
    (h : ∀ u b a, (M u b a).IsHomogeneous n) :
    U →ₗ[K] (A → Piece I K D) →ₗ[K] (B → Piece I K (D+n)) where
  toFun u := amplify D (M u) (h u)
  map_add' u v := by
    apply LinearMap.ext
    intro x
    funext b
    apply Subtype.ext
    simp only [LinearMap.add_apply, Pi.add_apply, Submodule.coe_add, amplify_apply, map_add,
      add_mulVec]
  map_smul' c u := by
    apply LinearMap.ext
    intro x
    funext b
    apply Subtype.ext
    simp only [RingHom.id_apply, LinearMap.smul_apply, Pi.smul_apply, Submodule.coe_smul_of_tower,
      amplify_apply, map_smul, smul_mulVec]

/-- The same amplification in coordinates of a direct-sum decomposition. -/
def inBlocks {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (D : ℕ) (M : U →ₗ[K] Matrix B A (MvPolynomial I K))
    (h : ∀ u b a, (M u b a).IsHomogeneous n)
    (e : (A → Piece I K D) ≃ₗ[K] X) (f : (B → Piece I K (D+n)) ≃ₗ[K] Y) :=
  (e.arrowCongr f).toLinearMap.comp (amplifyFamily D M h)

omit [Fintype I] [Fintype B] in
theorem inBlocks_rank {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (D : ℕ) (M : U →ₗ[K] Matrix B A (MvPolynomial I K))
    (h : ∀ u b a, (M u b a).IsHomogeneous n)
    (e : (A → Piece I K D) ≃ₗ[K] X) (f : (B → Piece I K (D+n)) ≃ₗ[K] Y) (u : U) :
    finrank K (LinearMap.range (inBlocks D M h e f u)) =
    finrank K (LinearMap.range (amplify D (M u) (h u))) := by
  let T := amplify D (M u) (h u)
  have he : inBlocks D M h e f u = f.toLinearMap.comp (T.comp e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro v
    rfl
  rw [he, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top T e.symm.range,
    LinearEquiv.finrank_map_eq]

/-- Pruning a genuine polynomial-matrix amplification. Only the
Cauchy and Pieri data of the change of basis, the homogeneous orbit
matrix, and the original pointwise split rank cap are supplied.
In particular no rank inequalities on the amplified map are assumed. -/
theorem amplified_pruning [Infinite K] (q H : ℕ) (hn : 2 ≤ n)
    (hI : Fintype.card I = (q+2)^2)
    (M : U →ₗ[K] Matrix B A (MvPolynomial I K)) (h : ∀ u b a, (M u b a).IsHomogeneous n)
    (split : ι → U) (P : U) (hP : P ∈ Submodule.span K (Set.range split))
    {R : ℕ} (hR : 0 < R) (hs : ∀ i g, ((M (split i)).map (eval g)).rank ≤ R)
    (g₀ : I → K) {θ : ℝ} (hθ : 0 ≤ θ) (hlt : θ < (((M P).map (eval g₀)).rank : ℝ)/R) :
    ∀ᶠ D : ℕ in Filter.atTop,
      ∀ (V : ↥(partitions q D) → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)]
        [∀ x, FiniteDimensional K (V x)] (W : ↥(partitions q (D+n)) → Type)
        [∀ y, AddCommGroup (W y)] [∀ y, Module K (W y)]
        (e : (A → Piece I K D) ≃ₗ[K] ((x : ↥(partitions q D)) → V x))
        (f : (B → Piece I K (D+n)) ≃ₗ[K] ((y : ↥(partitions q (D+n))) → W y)),
      (∀ x, (finrank K (V x) : ℝ) ≤ Fintype.card A * (weyl x.val)^2) →
      (∀ b x y v, inBlocks D M h e f b (Pi.single x v) y ≠ 0 → ∀ i, y.val i ≤ x.val i + n) →
      let T := prune (inBlocks D M h e f) (deletion K (H+2*n+2) V)
      0 < splitMax T split ∧ θ < quotient T split P ∧
      ∀ b x y v (hx : Separated (H+2*n+2) x.val),
        T b (keptInclusion K V x hx v) y ≠ 0 → ∀ z : ℤ,
        q+2-n < lengths x.val y.val z ∧ H < boxes x.val y.val z := by
  have ht := indexed_threshold (K := K) (B := U) (ι := ι)
    (H := H) (c := Fintype.card A) q n hR hθ hlt
  refine ht.mono ?_
  intro D hD V _ _ _ W _ _ e f hdim hPieri
  have h₁ := hD V _ (inBlocks D M h e f) split P hdim hP
  have h₂ := amplify_lower D (M P) (h P) g₀
  rw [piece_finrank K D (by omega) hI, ← inBlocks_rank D M h e f P] at h₂
  obtain ⟨hmax,hq⟩ := h₁ h₂ (fun i => by
    have hu := amplify_upper D (M (split i)) (h (split i)) (hs i)
    rw [piece_finrank K (D+n) (by omega) hI, ← inBlocks_rank D M h e f] at hu
    exact hu)
  exact ⟨hmax, hq, pruned_block hn (inBlocks D M h e f) hPieri⟩

end
end
end PermPaper4Barriers.Deep

