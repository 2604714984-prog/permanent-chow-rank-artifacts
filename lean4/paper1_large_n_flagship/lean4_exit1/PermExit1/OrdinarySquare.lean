module

public import PermExit1.Roots

/-!
The ordinary symmetric square of the degree-one image is a tensor quotient by
permutation relations only. Its multiplication still retains all diagonal terms.
The map to the subset layer is a separate reduction.
-/
@[expose] public section
noncomputable section
namespace PermExit1

open TensorProduct MvPolynomial LinearMap Finset

universe u v w

def swapRelations (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] :
    Submodule K (V ⊗[K] V) :=
  Submodule.span K {t | ∃ x y : V, t = x ⊗ₜ[K] y - y ⊗ₜ[K] x}

/-- Degree two of the ordinary symmetric algebra. -/
abbrev SymSquare (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] :=
  (V ⊗[K] V) ⧸ swapRelations K V

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] {n : ℕ}

def symPair (K : Type u) [Field K] {V : Type v} [AddCommGroup V] [Module K V] :
    V →ₗ[K] V →ₗ[K] SymSquare K V :=
  (TensorProduct.mk K V V).compr₂ (swapRelations K V).mkQ

theorem symPair_comm (x y : V) : symPair K x y = symPair K y x :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨x, y, rfl⟩)

/-- Lift an arbitrary symmetric bilinear map out of the ordinary square. -/
def symLift {W : Type w} [AddCommGroup W] [Module K W] (f : V →ₗ[K] V →ₗ[K] W)
    (hf : ∀ x y, f x y = f y x) : SymSquare K V →ₗ[K] W :=
  (swapRelations K V).liftQ (TensorProduct.lift f) (by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, mem_ker, map_sub, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, hf, sub_self])

theorem symLift_pair {W : Type w} [AddCommGroup W] [Module K W] (f : V →ₗ[K] V →ₗ[K] W)
    (hf : ∀ x y, f x y = f y x) (x y : V) : symLift f hf (symPair K x y) = f x y :=
  rfl

def cellOp (K : Type u) [Field K] (g : Cell n) : Op K n 1 :=
  ⟨X g, isHomogeneous_X K g⟩

def quadraticPartial (g : Cell n) : Op K n 2 →ₗ[K] Op K n 1 where
  toFun q := ⟨pderiv g q.val, IsHomogeneous.pderiv (show q.val.IsHomogeneous 2 from q.property)⟩
  map_add' x y := Subtype.ext (map_add (pderiv g) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (pderiv g).toLinearMap c x.val)

def firstSymbol (a : Cell n → K) : Op K n 1 := linear K n a

theorem firstSymbol_surj :
    Function.Surjective (firstSymbol (n := n) (K := K)) := (linear K n).surjective

theorem quadraticPartial_mul (a b : Cell n → K) (g : Cell n) :
    quadraticPartial g (mulOp (firstSymbol a) (firstSymbol b)) =
      a g • (firstSymbol b : Op K n 1) + b g • (firstSymbol a : Op K n 1) := by
  apply Subtype.ext
  change pderiv g ((linear K n a).val * (linear K n b).val) =
    a g • (linear K n b).val + b g • (linear K n a).val
  rw [pderiv_mul, pderiv_linear, pderiv_linear, mul_comm _ (C (b g)), C_mul', C_mul']

theorem cellOp_sum (a : Cell n → K) :
    ∑ g, a g • cellOp K g = firstSymbol a := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, cellOp, firstSymbol, linear_apply]

/-- Polarization of a physical quadratic symbol along an arbitrary first-degree map.
The product rule below certifies the induced ordinary symmetric-square map. -/
def symSquareMap (f : Op K n 1 →ₗ[K] V) : Op K n 2 →ₗ[K] SymSquare K V :=
  (2 : K)⁻¹ • ∑ g : Cell n, (symPair K (f (cellOp K g))).comp (f.comp (quadraticPartial g))

theorem symSquareMap_mul [CharZero K] (f : Op K n 1 →ₗ[K] V) (a b : Op K n 1) :
    symSquareMap f (mulOp a b) = symPair K (f a) (f b) := by
  obtain ⟨c, rfl⟩ := firstSymbol_surj a
  obtain ⟨d, rfl⟩ := firstSymbol_surj b
  have hs (u : Cell n → K) (v : V) :
      ∑ g, u g • symPair K (f (cellOp K g)) v = symPair K (f (firstSymbol u)) v := by
    rw [← cellOp_sum]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [symSquareMap, LinearMap.smul_apply, LinearMap.sum_apply, comp_apply,
    quadraticPartial_mul, map_add, map_smul, sum_add_distrib, hs]
  rw [symPair_comm, ← two_smul K, inv_smul_smul₀ (by norm_num)]

theorem symSquareMap_surj [CharZero K] (f : Op K n 1 →ₗ[K] V) (hf : Function.Surjective f) :
    Function.Surjective (symSquareMap f) := by
  intro q
  obtain ⟨t, rfl⟩ := (swapRelations K V).mkQ_surjective q
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    exact ⟨mulOp a b, symSquareMap_mul f a b⟩
  | add s t ihs iht =>
    obtain ⟨a, ha⟩ := ihs
    obtain ⟨b, hb⟩ := iht
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩

variable (L : Parent K n) (n2 : 2 ≤ n)

/-- Multiplication in the slot algebra annihilates the squares of individual slots. -/
def eraseSquares : SymSquare K (Phi L 1 (by omega)) →ₗ[K] Layer K (Fin n) 2 :=
  let A := Phi L 1 (by omega : 1 ≤ n)
  symLift ((layerMul.compl₂ A.subtype).comp A.subtype) (by
    intro x y
    apply embedLayer_injective
    change embedLayer (layerMul x.val y.val) = embedLayer (layerMul y.val x.val)
    rw [embedLayer_layerMul, embedLayer_layerMul, sqMul_comm])

theorem eraseSquares_pair (x y : Phi L 1 (by omega)) :
    eraseSquares L n2 (symPair K x y) = layerMul x.val y.val := rfl

/-- The reduction commutes with the physical operators on every quadratic, including
repeated cells. The scalar two comes from the degree, by Euler's identity. -/
theorem eraseSquares_comp [CharZero K] :
    (eraseSquares L n2).comp (symSquareMap (phi L 1 (by omega)).rangeRestrict) =
      phi L 2 n2 := by
  apply LinearMap.ext
  intro q
  let f := (phi L 1 (by omega : 1 ≤ n)).rangeRestrict
  have he (g : Cell n) :
      eraseSquares L n2 (symPair K (f (cellOp K g)) (f (quadraticPartial g q))) =
        phi L 2 n2 (mulOp (cellOp K g) (quadraticPartial g q)) :=
    (phi_mul L n2 (cellOp K g) (quadraticPartial g q)).symm
  have hd : ∑ g, mulOp (cellOp K g) (quadraticPartial g q) = (2 : K) • q := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, mulOp_val, Submodule.coe_smul_of_tower]
    change ∑ g, X g * pderiv g q.val = (2 : K) • q.val
    simpa using euler (show Hom K n 2 from q)
  change eraseSquares L n2 (symSquareMap f q) = phi L 2 n2 q
  simp only [symSquareMap, LinearMap.smul_apply, LinearMap.sum_apply, comp_apply,
    map_smul, map_sum, he]
  rw [← map_sum, hd, map_smul, inv_smul_smul₀ (by norm_num)]

/-- Ordinary quadratic image of the physical annihilator on the actual first image. -/
def J_0 : Submodule K (SymSquare K (Phi L 1 (by omega))) :=
  (J_phys K n n2).map (symSquareMap (phi L 1 (by omega)).rangeRestrict)

theorem squareReduction [CharZero K] :
    (J_0 L n2).map (eraseSquares L n2) = J_i L n2 := by
  ext x
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, (LinearMap.congr_fun (eraseSquares_comp L n2) q).symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, LinearMap.congr_fun (eraseSquares_comp L n2) q⟩

end PermExit1
