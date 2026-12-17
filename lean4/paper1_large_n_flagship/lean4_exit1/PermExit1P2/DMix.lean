module

public import PermExit1P1.TraceBounds
public import PermExit1P2.QuadMass
public import PermExit1P2.Chart

@[expose] public section
noncomputable section
namespace Perm86.P2.DMix
open Real Finset Module Submodule
open _root_.Perm86.P1 (ortho orthoSpec mark mixRank meanMix scaling scaledSpace scaleEntry scaleInjective)
universe u
variable {K : Type u} [Field K] {n s m j : ℕ}

theorem tau_nonneg (V : Space K n s) (i : Fin n) : 0 ≤ Quad.tau V i := by
  have h : dim (piece V i false) ≤ dim (absentImage V i) := dim_mono (absentSub V i)
  change 0 ≤ dim (piece V i true)+dim (absentImage V i)-dim V
  linarith only [pieceSplit V i,h]

theorem matrix_mark (i : Fin n) : (mark s i).mulVecLin = wordProject ℂ s i := by
  refine LinearMap.ext fun x => ?_
  funext A
  by_cases h : i ∈ A.val <;> simp [mark, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, wordProject, h]

theorem matrix_away (i : Fin n) : (1-mark s i).mulVecLin = away ℂ s i := by
  refine LinearMap.ext fun x => ?_
  rw [Matrix.mulVecLin_apply,Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVecLin_apply,matrix_mark]
  rfl

theorem image_rank (V : Space ℂ n s) (T : P1.LayerOp n s) :
    (T * ortho V).rank = finrank ℂ (V.map T.mulVecLin) := by
  change finrank ℂ (T * ortho V).mulVecLin.range = _
  rw [Matrix.mulVecLin_mul,LinearMap.range_comp,(orthoSpec V).2]

theorem mix_eq_tau (V : Space ℂ n s) (i : Fin n) :
    (mixRank (ortho V) (mark s i) : ℝ) = Quad.tau V i := by
  have h : (ortho V).rank = finrank ℂ V := congrArg (fun W : Space ℂ n s => finrank ℂ W) (orthoSpec V).2
  rw [mixRank,image_rank,image_rank,matrix_mark,matrix_away,h]
  have a := tau_nonneg V i
  unfold Quad.tau absentImage dim at a ⊢
  rw [Nat.cast_sub (by exact_mod_cast (sub_nonneg.mp a)),Nat.cast_add]

theorem mean_eq (V : Space ℂ n s) :
    meanMix (ortho V) = (∑ i, Quad.tau V i)/(n*n.choose s:ℝ) := by
  simp only [meanMix,mix_eq_tau]

theorem image_dim (V : Space K n s) (f : Layer K n s →ₗ[K] Layer K n s)
    (hf : Function.Injective f) :
    dim (V.map f) = dim V := by
  unfold dim
  rw [← (Submodule.equivMapOfInjective f hf V).finrank_eq]

theorem map_commute (V : Space K n s) (f g : Layer K n s →ₗ[K] Layer K n s)
    (hg : ∀ x, g (f x) = f (g x)) :
    (V.map f).map g = (V.map g).map f := by
  rw [← Submodule.map_comp,← Submodule.map_comp,show g.comp f = f.comp g from LinearMap.ext hg]

theorem tau_map (V : Space K n s) (f : Layer K n s →ₗ[K] Layer K n s)
    (hf : Function.Injective f) (i : Fin n)
    (hg : ∀ x, wordProject K s i (f x) = f (wordProject K s i x)) :
    Quad.tau (V.map f) i = Quad.tau V i := by
  have h : ∀ x, away K s i (f x) = f (away K s i x) := by
    intro x
    simp only [away,LinearMap.sub_apply,LinearMap.id_apply,hg,map_sub]
  unfold Quad.tau absentImage
  rw [map_commute V _ _ hg,map_commute V _ _ h,image_dim _ _ hf,image_dim _ _ hf,image_dim _ _ hf]

theorem tau_diagonal (V : Space K n s) (f : Layer K n s →ₗ[K] Layer K n s)
    (a : Word n s → K) (hf : ∀ x A, f x A = a A * x A) (ha : ∀ A, a A ≠ 0) (i : Fin n) :
    Quad.tau (V.map f) i = Quad.tau V i := by
  apply tau_map
  · intro x y h
    funext A
    have b := congrFun h A
    rw [hf,hf] at b
    exact mul_left_cancel₀ (ha A) b
  intro x
  funext A
  by_cases h : i ∈ A.val <;> simp [wordProject,h,hf]

theorem scaled_tau (V : Space ℂ n s) (ξ : Fin n → ℝ) (i : Fin n) :
    Quad.tau (scaledSpace ξ V) i = Quad.tau V i := by
  apply tau_map V _ (scaleInjective ξ s)
  intro x
  funext A
  simp only [scaleEntry,wordProject,LinearMap.coe_mk,AddHom.coe_mk]
  split <;> simp

theorem scaled_mean (V : Space ℂ n s) (ξ : Fin n → ℝ) :
    meanMix (ortho (scaledSpace ξ V)) = (∑ i, Quad.tau V i)/(n*n.choose s:ℝ) := by
  simp only [mean_eq,scaled_tau]

theorem scaled_density (V : Space ℂ n s) (ξ : Fin n → ℝ) :
    P1.densityOf (scaledSpace ξ V) = density V := by
  unfold P1.densityOf density
  rw [show (↑(finrank ℂ (scaledSpace ξ V)):ℝ) = dim V from image_dim _ _ (scaleInjective ξ s)]

variable {R P : Flags n}

theorem tau_read (e : Starting.Labels R m) (V : Space K n s) (p : P ⊆ R)
    (hs : P.card+j=s) (h : Supported R P V) (i : Fin m) :
    Quad.tau (V.map (e.read K p hs)) i = Quad.tau V (e.f i) := by
  have eq : absentImage (V.map (e.read K p hs)) i =
      (absentImage V (e.f i)).map (e.read K p hs) := by
    unfold absentImage
    rw [← Submodule.map_comp,← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,away,LinearMap.sub_apply,LinearMap.id_apply,e.markRead,map_sub]
  have h' : Supported R P (absentImage V (e.f i)) := by
    rintro _ ⟨y,hy,rfl⟩ A hz
    exact h y hy A (fun z => hz (by simp [away,wordProject,z]))
  have g := e.piecesRead p hs h i true
  simp only [piece,ite_true] at g
  unfold Quad.tau
  rw [eq,e.dimRead p hs h',e.dimRead p hs h,g]

theorem sum_read (e : Starting.Labels R m) (V : Space K n s) (p : P ⊆ R)
    (hs : P.card+j=s) (h : Supported R P V) :
    ∑ i, Quad.tau (V.map (e.read K p hs)) i = ∑ i ∈ Rᶜ, Quad.tau V i := by
  rw [← e.onto,sum_map]
  exact sum_congr rfl (fun i _ => tau_read e V p hs h i)

theorem scaled_read (e : Starting.Labels R m) (V : Space ℂ n s) (p : P ⊆ R)
    (hs : P.card+j=s) (h : Supported R P V) (ξ : Fin m → ℝ) :
    meanMix (ortho (scaledSpace ξ (V.map (e.read ℂ p hs)))) =
      (∑ i ∈ Rᶜ, Quad.tau V i)/(m*m.choose j:ℝ) := by
  rw [scaled_mean,sum_read e V p hs h]

end Perm86.P2.DMix
