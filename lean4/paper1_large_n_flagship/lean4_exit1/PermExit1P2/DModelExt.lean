module

public import PermExit1P2.DModelField
public import PermExit1P2.GProduct
public import PermExit1P2.TallHull
public import PermExit1.BridgeScale

@[expose] public section
noncomputable section
/- Only the mixed ranks and the order of convolution use P2-specific data. -/
namespace Perm86.P2.Transport
open Module LinearMap
variable {F E : Type*} [Field F] [Field E] (σ : F →+* E) {I J : Type*}

export PermExit1.Bridge (ext intoExt ext_le imageExt dimExt extSpan select selectExt)

variable {n d s : ℕ}

theorem mapExt (V : Submodule F (I → F)) (f : (I → F) →ₗ[F] (J → F))
    (g : (I → E) →ₗ[E] (J → E)) (h : ∀ x, σ ∘ f x = g (σ ∘ x)) :
    ext σ (V.map f) = (ext σ V).map g := by
  unfold ext
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  simp only [h]

theorem tauExt (V : Space F n s) (i : Fin n) :
    Quad.tau (ext σ V) i = Quad.tau V i := by
  have pr (x : Layer F n s) : σ ∘ wordProject F s i x = wordProject E s i (σ ∘ x) := by
    funext A
    by_cases a : i ∈ A.val <;> simp [wordProject,a]
  have ab (x : Layer F n s) : σ ∘ away F s i x = away E s i (σ ∘ x) := by
    funext A
    simp only [away, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply,
      Function.comp_apply, map_sub]
    rw [← pr]
    rfl
  unfold Quad.tau absentImage dim
  rw [← mapExt σ V _ _ pr, ← mapExt σ V _ _ ab, dimExt, dimExt, dimExt]

def convolution (K : Type*) [Field K] (n d s : ℕ) :
    Layer K n d →ₗ[K] Layer K n s →ₗ[K] Layer K n (s+d) where
  toFun x := {
    toFun := fun y C => ∑ p ∈ Tall.pairs C d s, x p.1 * y p.2
    map_add' := by intros;funext C;simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by intros;funext C;simp [Finset.mul_sum,mul_left_comm] }
  map_add' := by intros;apply LinearMap.ext;intro y;funext C;simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intros;apply LinearMap.ext;intro y;funext C;simp [Finset.mul_sum,mul_assoc]

def product (W : Space F n d) (V : Space F n s) : Space F n (s+d) :=
  Submodule.map₂ (convolution F n d s) W V

theorem productEq [CharZero F] {B : P2BridgeInterface F n} (h : Tall.Product B)
    (W : Space F n d) (V : Space F n s) :
    Submodule.map₂ (B.mul d s) W V = product W V := by
  have e : B.mul d s = convolution F n d s :=
    LinearMap.ext fun x => LinearMap.ext fun y => funext (h d s x y)
  rw [e];rfl

/-- The two presentations agree after exchanging the two arguments. -/
theorem convolution_eq (K : Type*) [Field K] (n d s : ℕ) :
    convolution K n d s = Ground.mult K n d s :=
  LinearMap.ext fun x => LinearMap.ext fun y => funext fun C => (Ground.pairFormula x y C).symm

theorem product_swap (W : Space F n d) (V : Space F n s) :
    product W V = PermExit1.Bridge.product V W := by
  rw [product, convolution_eq]
  exact Submodule.map₂_flip PermExit1.layerMul V W

theorem mulScalar (u : Layer F n d) (v : Layer F n s) :
    σ ∘ convolution F n d s u v = convolution E n d s (σ ∘ u) (σ ∘ v) := by
  rw [convolution_eq F, convolution_eq E]
  exact PermExit1.Bridge.mulScalar σ v u

theorem mulExt (W : Space F n d) (V : Space F n s) :
    ext σ (product W V) = product (ext σ W) (ext σ V) := by
  rw [product_swap, product_swap]
  exact PermExit1.Bridge.mulExt σ V W

end Perm86.P2.Transport
