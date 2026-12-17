module

public import PermExit1P2.LeafReverse
public import PermExit1P2.LeafPure

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex
open Starting Quad

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {v : Cursor K n A.s}
    {z : EndPlan src} {a : QuadScale n z} {η : Flags n} {t : ℕ}
    {tree : ReadTree A B a.sel.tree.config}

def amount (z : EndPlan src) (v : Cursor K n s) (i : Fin n) :=
  (1+3/(z.span.L:ℝ))*stake v i + 60*v.shifted (z.span.L+3)

theorem costAt (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    (hv : (tree.flow η).reached t v) (ht : t ≤ a.T)
    (good : Good a.sel.tree L tree.openSites η)
    (r : reachable n a.T v.m v.occupation) (h : v.hits.card ≤ A.s) (i : Fin n) (hi : i ∉ v.R) :
    let θ := (v.occupation:ℝ)/v.m;
    -(θ*(1-θ))*amount z v i ≤
      dim (purePresent (v.pieces 0) i)/v.m.choose v.occupation-θ*v.level 0 := by
  intro θ
  obtain ⟨e⟩ := Labels.make v.R
  have y : i ∈ univ.map e.f := e.onto.symm ▸ mem_compl.mpr hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp y
  have u := a.room _ _ r
  have lo : 0 < v.occupation := by omega
  have up : v.occupation < v.m := by omega
  have t₀ : 0 ≤ θ*(1-θ) := mul_nonneg (by unfold θ;positivity)
    (sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast up.le) (by positivity)))
  have hs := (tree.common laws η hv 0).1
  have eq : v.hits.card+v.occupation=A.s+0 := by unfold Cursor.occupation;omega
  let V := (v.pieces 0).map (e.read K v.subset eq)
  have c := centered V j lo up
  have b : v.level 0 = density V := by
    unfold Cursor.level density V
    rw [e.dimRead v.subset eq hs];rfl
  rw [← pureRead e v.subset eq hs j,b]
  refine le_trans ?_ c.symm.le
  have k := reverseAt cols laws alg f hv ht good r e h j
  rw [neg_mul,← mul_neg]
  apply mul_le_mul_of_nonneg_left _ t₀
  unfold amount stake
  rw [neg_add_rev,add_comm,← sub_eq_add_neg,← neg_mul]
  exact k

theorem centeredLeaf (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    (hv : (tree.flow η).reached t v) (ht : t ≤ a.T)
    (good : Good a.sel.tree L tree.openSites η)
    (r : reachable n a.T v.m v.occupation) (h : v.hits.card ≤ A.s) (hs : H ⊆ v.Rᶜ) :
    let θ := (v.occupation:ℝ)/v.m;
    -(θ*(1-θ))*(∑ i ∈ H, amount z v i) ≤
      ∑ k ∈ range (timeEnd n), weight H (v.pieces 0) (v.m.choose v.occupation) k*
        (size H k-H.card*θ) := by
  intro θ
  rw [mul_sum]
  refine le_trans ?_ (firstMoment _ _ _ (by positivity) _)
  exact sum_le_sum fun i hi => costAt cols laws alg f hv ht good r h i (mem_compl.mp (hs hi))
