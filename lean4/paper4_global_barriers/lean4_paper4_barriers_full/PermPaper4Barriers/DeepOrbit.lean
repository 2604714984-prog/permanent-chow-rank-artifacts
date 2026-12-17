module

public import PermPaper4Barriers.DeepAmplification
public import Mathlib.LinearAlgebra.Dual.Lemmas

open Module Matrix MvPolynomial Finset
namespace PermPaper4Barriers.Deep
@[expose] public section
noncomputable section

variable {K J A B : Type} [Field K] [Fintype J] [Fintype A] [Fintype B]
  {D n N : ℕ}
local instance finitePiece : Module.Finite K (Piece J K D) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg J K D)

open scoped Pointwise

/-- The complete affine cone of products of n linear forms. -/
def splitForm (x : Fin n → Piece J K 1) : Piece J K n :=
  ⟨∏ i, (x i).val, by
    rw [mem_homogeneousSubmodule]
    simpa using IsHomogeneous.prod univ (fun i => (x i).val) (fun _ => 1)
      (fun i _ => (mem_homogeneousSubmodule 1 _).mp (x i).property)⟩

omit [Fintype J] in
theorem span_split : Submodule.span K (Set.range (splitForm (n := n) (J := J) (K := K))) = ⊤ := by
  let E := homogeneousSubmodule J K n
  let H := homogeneousSubmodule J K 1
  have hm : E.subtype '' Set.range (splitForm (n := n) (J := J) (K := K)) =
      ((H : Set (MvPolynomial J K)) ^ n) := by
    ext p
    constructor
    · rintro ⟨_, ⟨x,rfl⟩, rfl⟩
      exact Set.mem_pow_iff_prod.mpr ⟨fun i => (x i).val, fun i => (x i).property, rfl⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := Set.mem_pow_iff_prod.mp h
      exact ⟨_, ⟨fun i => ⟨x i, hx i⟩, rfl⟩, rfl⟩
  apply Submodule.map_injective_of_injective E.subtype_injective
  rw [Submodule.map_span, hm, Submodule.map_top, Submodule.range_subtype,
    ← Submodule.pow_eq_span_pow_set]
  exact homogeneousSubmodule_one_pow K n

/-- Action of the full endomorphism monoid, not just invertible matrices. -/
def column (g : J × J → K) (j : J) : MvPolynomial J K :=
  ∑ i, C (g (i,j)) * X i

theorem column_hom (g : J × J → K) (j : J) : (column g j).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X ..)

def act (g : J × J → K) (n : ℕ) : Piece J K n →ₗ[K] Piece J K n :=
  ((aeval (column g)).toLinearMap.domRestrict _).codRestrict _ (by
    intro F
    rw [mem_homogeneousSubmodule]
    have h := ((mem_homogeneousSubmodule n _).mp F.property).aeval (column g) (column_hom g)
    rw [one_mul] at h
    exact h)

theorem act_apply (g : J × J → K) (F : Piece J K n) :
    (act g n F).val = aeval (column g) F.val := rfl

theorem act_id [DecidableEq J] (F : Piece J K n) :
    act (fun p => if p.1 = p.2 then (1:K) else 0) n F = F := by
  have h : column (fun p : J × J => if p.1 = p.2 then (1:K) else 0) = X := by
    funext j
    unfold column
    rw [sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  apply Subtype.ext
  rw [act_apply, h, aeval_X_left]
  rfl

theorem act_split (g : J × J → K) (x : Fin n → Piece J K 1) :
    act g n (splitForm x) = splitForm (fun i => act g 1 (x i)) := by
  apply Subtype.ext
  simp [act_apply, splitForm, map_prod]

/-- Dual generation by evaluation, used to recover the polynomial entries
of the orbit matrix without a base extension of the flattening. -/
def point (x : J → K) (n : ℕ) : Piece J K n →ₗ[K] K :=
  (aeval x).toLinearMap.domRestrict _

variable [Infinite K]

theorem span_point : Submodule.span K (Set.range (fun x : J → K => point x n)) = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro F hF
  by_contra! h
  apply hF
  apply Subtype.ext
  apply MvPolynomial.funext
  intro x
  have ht : aeval x F.val = 0 := h (point x n) (Set.mem_range_self _)
  rw [aeval_eq_eval] at ht
  exact ht.trans (map_zero _).symm

omit [Infinite K] in
theorem point_orbit (x : J → K) (F : Piece J K n) :
    ∃ p : MvPolynomial (J × J) K, p.IsHomogeneous n ∧
      ∀ g, eval g p = point x n (act g n F) := by
  let y : J → MvPolynomial (J × J) K := fun j => ∑ i, C (x i) * X (i,j)
  refine ⟨aeval y F.val, ?_, ?_⟩
  · have h := ((mem_homogeneousSubmodule n _).mp F.property).aeval y
      (n := 1) (fun j => IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X ..))
    rwa [one_mul] at h
  intro g
  have ha : (aeval g : MvPolynomial (J × J) K →ₐ[K] K).comp (aeval y) =
      (aeval x).comp (aeval (column g)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [y, column, map_sum, mul_comm]
  change eval g (aeval y F.val) = aeval x (aeval (column g) F.val)
  rw [← aeval_eq_eval]
  exact DFunLike.congr_fun ha F.val

theorem polynomial_entry (F : Piece J K n) (l : Piece J K n →ₗ[K] K) :
    ∃ p : MvPolynomial (J × J) K, p.IsHomogeneous n ∧ ∀ g, eval g p = l (act g n F) := by
  have hl : l ∈ Submodule.span K (Set.range (fun x : J → K => point x n)) := by
    rw [span_point]
    exact Submodule.mem_top
  induction hl using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨x,rfl⟩ := hl
    exact point_orbit x F
  | zero =>
    exact ⟨0, isHomogeneous_zero .., fun _ => map_zero _⟩
  | add l r _ _ ih ir =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ir
    exact ⟨p+q, hp.add hq, fun g => by rw [map_add, ep, eq, LinearMap.add_apply]⟩
  | smul a l _ ih =>
    obtain ⟨p,hp,ep⟩ := ih
    exact ⟨C a * p, hp.C_mul a, fun g => by rw [map_mul, eval_C, ep, LinearMap.smul_apply, smul_eq_mul]⟩

/-- The homogeneous polynomial matrix g ↦ M(g·F). -/
def orbit (M : Piece J K n →ₗ[K] Matrix B A K) :
    Piece J K n →ₗ[K] Matrix B A (MvPolynomial (J × J) K) where
  toFun F := Matrix.of fun b a => (polynomial_entry F ((Matrix.entryLinearMap K K b a).comp M)).choose
  map_add' F G := by
    apply Matrix.ext
    intro b a
    apply MvPolynomial.funext
    intro g
    let l := (Matrix.entryLinearMap K K b a).comp M
    dsimp only [Matrix.add_apply, Matrix.of_apply]
    rw [(polynomial_entry (F+G) l).choose_spec.2, map_add (eval g),
      (polynomial_entry F l).choose_spec.2, (polynomial_entry G l).choose_spec.2,
      map_add, map_add]
  map_smul' c F := by
    apply Matrix.ext
    intro b a
    apply MvPolynomial.funext
    intro g
    let l := (Matrix.entryLinearMap K K b a).comp M
    dsimp only [RingHom.id_apply, Matrix.smul_apply, Matrix.of_apply]
    rw [(polynomial_entry (c • F) l).choose_spec.2, MvPolynomial.smul_eq_C_mul, map_mul, eval_C,
      (polynomial_entry F l).choose_spec.2, map_smul, map_smul, smul_eq_mul]

omit [Fintype A] [Fintype B] in
theorem orbit_hom (M : Piece J K n →ₗ[K] Matrix B A K) (F : Piece J K n) (b : B) (a : A) :
    (orbit M F b a).IsHomogeneous n :=
  (polynomial_entry F ((Matrix.entryLinearMap K K b a).comp M)).choose_spec.1

omit [Fintype A] [Fintype B] in
theorem orbit_eval (M : Piece J K n →ₗ[K] Matrix B A K) (F : Piece J K n) (g : J × J → K) :
    (orbit M F).map (eval g) = M (act g n F) := by
  apply Matrix.ext
  intro b a
  exact (polynomial_entry F ((Matrix.entryLinearMap K K b a).comp M)).choose_spec.2 g

/-- The actual maximum over all products of n linear forms. -/
def productRank (M : Piece J K n →ₗ[K] Matrix B A K) :=
  ⨆ x, (M (splitForm x)).rank

omit [Fintype J] [Fintype B] [Infinite K] in
theorem rank_le_productRank (M : Piece J K n →ₗ[K] Matrix B A K) (x : Fin n → Piece J K 1) :
    (M (splitForm x)).rank ≤ productRank M := by
  apply le_ciSup (f := fun x => (M (splitForm x)).rank) _ x
  refine ⟨Fintype.card A, ?_⟩
  rintro _ ⟨y,rfl⟩
  exact rank_le_card_width _

omit [Fintype J] [Fintype B] [Infinite K] in
theorem productRank_pos {M : Piece J K n →ₗ[K] Matrix B A K} (h : M ≠ 0) :
    0 < productRank M := by
  by_contra! hz
  apply h
  apply LinearMap.ker_eq_top.mp
  rw [← span_split]
  apply le_antisymm
  · rw [span_split]
    exact le_top
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  have hr := Nat.eq_zero_of_le_zero ((rank_le_productRank M x).trans hz)
  unfold Matrix.rank at hr
  have ht := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)
  classical
  apply Matrix.ext
  intro b a
  have hv : (M (splitForm x) *ᵥ Pi.single a (1:K)) b = 0 :=
    congrFun (DFunLike.congr_fun ht (Pi.single a 1)) b
  simpa [mulVec_single] using hv

/-- Apply the persistence theorem directly to any nonzero linear flattening
of degree-n forms and any target P. An indexed Cauchy decomposition with
its Weyl dimensions and the Pieri increment condition remain explicit inputs. -/
theorem orbit_pruning (q H : ℕ) (hn : 2 ≤ n)
    (hJ : Fintype.card J = q+2)
    {M : Piece J K n →ₗ[K] Matrix B A K} (hM : M ≠ 0)
    (P : Piece J K n) {θ : ℝ} (hθ : 0 ≤ θ) (hlt : θ < ((M P).rank : ℝ)/productRank M) :
    ∀ᶠ D : ℕ in Filter.atTop,
      ∀ (V : ↥(partitions q D) → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)]
        [∀ x, FiniteDimensional K (V x)] (W : ↥(partitions q (D+n)) → Type)
        [∀ y, AddCommGroup (W y)] [∀ y, Module K (W y)]
        (e : (A → Piece (J × J) K D) ≃ₗ[K] ((x : ↥(partitions q D)) → V x))
        (f : (B → Piece (J × J) K (D+n)) ≃ₗ[K] ((y : ↥(partitions q (D+n))) → W y)),
      (∀ x, (finrank K (V x) : ℝ) ≤ Fintype.card A * (weyl x.val)^2) →
      (∀ b x y v, inBlocks D (orbit M) (orbit_hom M) e f b (Pi.single x v) y ≠ 0 →
        ∀ i, y.val i ≤ x.val i + n) →
      let T := prune (inBlocks D (orbit M) (orbit_hom M) e f) (deletion K (H+2*n+2) V)
      0 < splitMax T splitForm ∧ θ < quotient T splitForm P ∧
      ∀ b x y v (hx : Separated (H+2*n+2) x.val),
        T b (keptInclusion K V x hx v) y ≠ 0 → ∀ z : ℤ,
        q+2-n < lengths x.val y.val z ∧ H < boxes x.val y.val z := by
  classical
  have hI : Fintype.card (J × J) = (q+2)^2 := by rw [Fintype.card_prod, hJ, sq]
  refine amplified_pruning q H hn hI (orbit M) (orbit_hom M) splitForm P ?_
    (productRank_pos hM) ?_ (fun p => if p.1 = p.2 then 1 else 0) hθ ?_
  · rw [span_split]
    exact Submodule.mem_top
  · intro i g
    rw [orbit_eval, act_split]
    exact rank_le_productRank M _
  · rwa [orbit_eval, act_id]

section Equivariance

/-- Composition in the matrix monoid in entry coordinates. -/
def mm (g h : J × J → K) (p : J × J) : K := ∑ i, g (p.1,i) * h (i,p.2)

omit [Infinite K] in
theorem column_comp (g h : J × J → K) (j : J) :
    aeval (column g) (column h j) = column (mm g h) j := by
  simp only [column, mm, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl ?_)
  intro k _
  ring

omit [Infinite K] in
theorem act_mul (g h : J × J → K) (F : Piece J K n) :
    act g n (act h n F) = act (mm g h) n F := by
  have he : (aeval (column g) : MvPolynomial J K →ₐ[K] MvPolynomial J K).comp
      (aeval (column h)) = aeval (column (mm g h)) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, aeval_X, column_comp, aeval_X]
  exact Subtype.ext (DFunLike.congr_fun he F.val)

/-- Right translation on coordinate functions of End(V). -/
def rightVar (h : J × J → K) (p : J × J) : MvPolynomial (J × J) K :=
  ∑ i, C (h (i,p.2)) * X (p.1,i)

omit [Infinite K] in
theorem rightVar_hom (h : J × J → K) (p : J × J) : (rightVar h p).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X ..)

def translate (h : J × J → K) (D : ℕ) :
    Piece (J × J) K D →ₗ[K] Piece (J × J) K D :=
  ((aeval (rightVar h)).toLinearMap.domRestrict _).codRestrict _ (by
    intro F
    rw [mem_homogeneousSubmodule]
    have hp := ((mem_homogeneousSubmodule D _).mp F.property).aeval (rightVar h) (rightVar_hom h)
    rw [one_mul] at hp
    exact hp)

omit [Infinite K] in
theorem translate_apply (h : J × J → K) (F : Piece (J × J) K D) :
    (translate h D F).val = aeval (rightVar h) F.val := rfl

omit [Infinite K] in
theorem eval_right (g h : J × J → K) (p : MvPolynomial (J × J) K) :
    eval g (aeval (rightVar h) p) = eval (mm g h) p := by
  have he : (aeval g : MvPolynomial (J × J) K →ₐ[K] K).comp (aeval (rightVar h)) =
      aeval (mm g h) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [rightVar, mm, map_sum, mul_comm]
  rw [← aeval_eq_eval, ← aeval_eq_eval]
  exact DFunLike.congr_fun he p

omit [Fintype A] [Fintype B] in
theorem orbit_covariant (M : Piece J K n →ₗ[K] Matrix B A K) (h : J × J → K)
    (F : Piece J K n) (b : B) (a : A) :
    aeval (rightVar h) (orbit M F b a) = orbit M (act h n F) b a := by
  apply MvPolynomial.funext
  intro g
  rw [eval_right]
  change ((orbit M F).map (eval (mm g h))) b a =
    ((orbit M (act h n F)).map (eval g)) b a
  rw [orbit_eval, orbit_eval, act_mul]

omit [Fintype B] in
/-- Full right-translation covariance of the multiplication amplifier,
including singular endomorphisms. -/
theorem amplify_equivariant (M : Piece J K n →ₗ[K] Matrix B A K) (h : J × J → K)
    (F : Piece J K n) (v : A → Piece (J × J) K D) (b : B) :
    translate h (D+n) (amplifyFamily D (orbit M) (orbit_hom M) F v b) =
    amplifyFamily D (orbit M) (orbit_hom M) (act h n F) (fun a => translate h D (v a)) b := by
  apply Subtype.ext
  change (translate h (D+n) (amplify D (orbit M F) (orbit_hom M F) v b)).val =
    (amplify D (orbit M (act h n F)) (orbit_hom M _) (fun a => translate h D (v a)) b).val
  simp only [translate_apply, amplify_apply, mulVec, dotProduct, map_sum, map_mul, orbit_covariant]

end Equivariance

section Polynomial

omit [Infinite K] in
theorem mm_assoc (g h k : J × J → K) : mm (mm g h) k = mm g (mm h k) := by
  funext p
  simp only [mm, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem translate_mul (g h : J × J → K) (p : Piece (J × J) K D) :
    translate g D (translate h D p) = translate (mm g h) D p := by
  apply Subtype.ext
  apply MvPolynomial.funext
  intro k
  simp only [translate_apply, eval_right, mm_assoc]

theorem translate_id [DecidableEq J] (p : Piece (J × J) K D) :
    translate (fun ij => if ij.1 = ij.2 then (1:K) else 0) D p = p := by
  apply Subtype.ext
  apply MvPolynomial.funext
  intro k
  rw [translate_apply, eval_right]
  congr 2
  funext ij
  simp [mm]

/-- Every matrix coefficient of right translation is a polynomial in the
entries of the translating endomorphism. -/
theorem translate_entry (p : Piece (J × J) K D) (l : Piece (J × J) K D →ₗ[K] K) :
    ∃ q : MvPolynomial (J × J) K, q.IsHomogeneous D ∧ ∀ h, eval h q = l (translate h D p) := by
  have hl : l ∈ Submodule.span K (Set.range (fun x : J × J → K => point x D)) := by
    rw [span_point]
    exact Submodule.mem_top
  induction hl using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨g,rfl⟩ := hl
    let y : J × J → MvPolynomial (J × J) K :=
      fun ij => ∑ a, C (g (ij.1,a)) * X (a,ij.2)
    refine ⟨aeval y p.val, ?_, ?_⟩
    · have hm := ((mem_homogeneousSubmodule D _).mp p.property).aeval y
        (n := 1) (fun j => IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X ..))
      rwa [one_mul] at hm
    intro h
    have he : (aeval h : MvPolynomial (J × J) K →ₐ[K] K).comp (aeval y) =
        aeval (mm g h) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [y, mm, map_sum]
    change eval h (aeval y p.val) = aeval g (translate h D p).val
    rw [aeval_eq_eval, translate_apply, eval_right, ← aeval_eq_eval, ← aeval_eq_eval]
    exact DFunLike.congr_fun he p.val
  | zero =>
    exact ⟨0, isHomogeneous_zero .., fun _ => map_zero _⟩
  | add l r _ _ ih ir =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ir
    exact ⟨p+q, hp.add hq, fun g => by rw [map_add, ep, eq, LinearMap.add_apply]⟩
  | smul a l _ ih =>
    obtain ⟨p,hp,ep⟩ := ih
    exact ⟨C a * p, hp.C_mul a, fun g => by rw [map_mul, eval_C, ep, LinearMap.smul_apply, smul_eq_mul]⟩

variable {E T : Type} [AddCommGroup E] [Module K E] [AddCommGroup T] [Module K T]

/-- Monoid action with homogeneous matrix coefficients, on all endomorphisms. -/
def PolyRep [DecidableEq J] (ρ : (J × J → K) → E →ₗ[K] E) (D : ℕ) : Prop :=
  (∀ v, ρ (fun ij => if ij.1 = ij.2 then 1 else 0) v = v) ∧
  (∀ g h v, ρ g (ρ h v) = ρ (mm g h) v) ∧
  ∀ v (l : E →ₗ[K] K), ∃ p : MvPolynomial (J × J) K,
    p.IsHomogeneous D ∧ ∀ h, eval h p = l (ρ h v)

/-- Any invariant subspace of copies of the degree D component inherits
a polynomial action, including the retained source. -/
theorem inherited [DecidableEq J] (ρ : (J × J → K) → E →ₗ[K] E)
    (e : E →ₗ[K] (A → Piece (J × J) K D)) (he : Function.Injective e)
    (hρ : ∀ g v i, e (ρ g v) i = translate g D (e v i)) : PolyRep ρ D := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro v
    apply he
    funext i
    rw [hρ, translate_id]
  · intro g h v
    apply he
    funext i
    rw [hρ,hρ,hρ,translate_mul]
  intro v l
  obtain ⟨u,hu⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  let L : (A → Piece (J × J) K D) →ₗ[K] K := l.comp u
  have hL (x : E) : L (e x) = l x := congrArg l (DFunLike.congr_fun hu x)
  let L' := fun i => L.comp (LinearMap.single K (fun _ : A => Piece (J × J) K D) i)
  choose p hp ep using fun i => translate_entry (e v i) (L' i)
  refine ⟨∑ i, p i, IsHomogeneous.sum _ _ _ (fun i _ => hp i), ?_⟩
  intro h
  rw [map_sum, ← hL (ρ h v)]
  have hl' (z : A → Piece (J × J) K D) : ∑ i, L' i (z i) = L z := by
    simp only [L', LinearMap.comp_apply, LinearMap.single_apply, ← map_sum, univ_sum_single]
  rw [← hl']
  exact sum_congr rfl (fun i _ => by rw [ep, hρ])

def relabel (e : (A → Piece (J × J) K D) ≃ₗ[K] E) (h : J × J → K) : E →ₗ[K] E :=
  e.toLinearMap.comp (LinearMap.pi (fun i => (translate h D).comp
    ((LinearMap.proj i).comp e.symm.toLinearMap)))

omit [Infinite K] [Fintype A] in
theorem relabel_apply (e : (A → Piece (J × J) K D) ≃ₗ[K] E) (h : J × J → K) (v : E) :
    relabel e h v = e (fun i => translate h D (e.symm v i)) := rfl

theorem relabel_poly [DecidableEq J] (e : (A → Piece (J × J) K D) ≃ₗ[K] E) :
    PolyRep (relabel e) D :=
  inherited _ e.symm.toLinearMap e.symm.injective (by
    intro g v i
    simp [relabel_apply])

variable {G : Type} [AddCommGroup G] [Module K G]

def restricted (e : (A → Piece (J × J) K D) ≃ₗ[K] E) (test : E →ₗ[K] G)
    (hs : ∀ g x, x ∈ LinearMap.ker test → relabel e g x ∈ LinearMap.ker test)
    (g : J × J → K) : (LinearMap.ker test) →ₗ[K] (LinearMap.ker test) :=
  (relabel e g).restrict (hs g)

theorem restricted_poly [DecidableEq J] (e : (A → Piece (J × J) K D) ≃ₗ[K] E)
    (test : E →ₗ[K] G) (hs : ∀ g x, x ∈ LinearMap.ker test → relabel e g x ∈ LinearMap.ker test) :
    PolyRep (restricted e test hs) D :=
  inherited _ (e.symm.toLinearMap.comp (LinearMap.ker test).subtype)
    (e.symm.injective.comp (LinearMap.ker test).subtype_injective) (by
      intro g v i
      change e.symm (relabel e g v.val) i = _
      rw [relabel_apply, LinearEquiv.symm_apply_apply]
      rfl)

omit [Infinite K] [Fintype A] [Fintype B] in
theorem relabel_stable {q L : ℕ} {V : ↥(partitions q D) → Type}
    [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)]
    (e : (A → Piece (J × J) K D) ≃ₗ[K] ((x : ↥(partitions q D)) → V x))
    (hdiag : ∀ g x y v, x ≠ y → relabel e g (Pi.single x v) y = 0) :
    ∀ g a, a ∈ LinearMap.ker (deletion K L V) →
      relabel e g a ∈ LinearMap.ker (deletion K L V) := by
  intro g a ha
  rw [retained_iff] at ha ⊢
  intro y hy
  by_contra h
  apply hy
  change ((LinearMap.proj y : ((x : ↥(partitions q D)) → V x) →ₗ[K] V y).comp (relabel e g)) a = 0
  rw [← univ_sum_single a, map_sum]
  apply sum_eq_zero
  intro x _
  by_cases he : x = y
  · subst x
    have hz : a y = 0 := Classical.byContradiction fun hne => h (ha _ hne)
    simp [hz]
  · exact hdiag _ _ _ _ he

omit [Fintype B] in
theorem inBlocks_apply (M : Piece J K n →ₗ[K] Matrix B A K)
    (e : (A → Piece (J × J) K D) ≃ₗ[K] E)
    (f : (B → Piece (J × J) K (D+n)) ≃ₗ[K] T) (F : Piece J K n) (v : E) :
    inBlocks D (orbit M) (orbit_hom M) e f F v =
      f (amplifyFamily D (orbit M) (orbit_hom M) F (e.symm v)) := rfl

omit [Fintype B] in
/-- Equivariance for precisely the pruned source and the original target. -/
theorem pruned_equivariant (M : Piece J K n →ₗ[K] Matrix B A K)
    (e : (A → Piece (J × J) K D) ≃ₗ[K] E)
    (f : (B → Piece (J × J) K (D+n)) ≃ₗ[K] T)
    (test : E →ₗ[K] G) (hs : ∀ g x, x ∈ LinearMap.ker test → relabel e g x ∈ LinearMap.ker test)
    (g : J × J → K) (F : Piece J K n) (v : LinearMap.ker test) :
    let L := prune (inBlocks D (orbit M) (orbit_hom M) e f) test
    relabel f g (L F v) = L (act g n F) (restricted e test hs g v) := by
  change relabel f g (inBlocks D (orbit M) (orbit_hom M) e f F v.val) =
    inBlocks D (orbit M) (orbit_hom M) e f (act g n F) (relabel e g v.val)
  simp only [relabel_apply, inBlocks_apply, LinearEquiv.symm_apply_apply]
  exact congrArg f (funext (amplify_equivariant M g F (e.symm v.val)))

end Polynomial

end
end
end PermPaper4Barriers.Deep

