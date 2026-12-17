module
public import PermAllN.Wave93B.SpanAxes
public import PermAllN.Wave93B.Masks

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Clifford
set_option maxHeartbeats 1600000

variable {K ι : Type*} [Field K]

abbrev BoardV (K ι : Type*) (n : ℕ) := Box n × ι → K

def fiber (f : BoardV K ι n) (a b : Face n) : ι → K := fun u => f ((a,b),u)

theorem by_fiber {x y : Module.End K (BoardV K ι n)}
    (h : ∀ f a b, fiber (x f) a b = fiber (y f) a b) : x=y := by
  apply LinearMap.ext
  intro f
  funext ⟨⟨a,b⟩,u⟩
  exact congrFun (h f a b) u

structure Pair (K ι : Type*) [Field K] (n : ℕ) where
  R : Fin n → Module.End K (ι → K)
  S : Fin n → Module.End K (ι → K)
  R2 : ∀ i v, R i (R i v) = v
  S2 : ∀ i v, S i (S i v) = v
  RR : ∀ i j, i≠j → ∀ v, R i (R j v) = -(R j (R i v))
  SS : ∀ i j, i≠j → ∀ v, S i (S j v) = -(S j (S i v))
  RS : ∀ i j v, R i (S j v) = S j (R i v)

variable (G : Pair K ι n)

def dx (i : Fin n) : Module.End K (BoardV K ι n) where
  toFun f p := if i ∈ p.1.1 then G.R i (fiber f (p.1.1.erase i) p.1.2) p.2 else 0
  map_add' f g := by
    funext p
    change (if _ then G.R i (fiber f _ _ + fiber g _ _) _ else 0) = _
    simp only [map_add,Pi.add_apply]
    split <;> simp
  map_smul' c f := by
    funext p
    change (if _ then G.R i (c • fiber f _ _) _ else 0) = _
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
    split <;> simp

def dy (i : Fin n) : Module.End K (BoardV K ι n) where
  toFun f p := if i ∈ p.1.2 then G.S i (fiber f p.1.1 (p.1.2.erase i)) p.2 else 0
  map_add' f g := by
    funext p
    change (if _ then G.S i (fiber f _ _ + fiber g _ _) _ else 0) = _
    simp only [map_add,Pi.add_apply]
    split <;> simp
  map_smul' c f := by
    funext p
    change (if _ then G.S i (c • fiber f _ _) _ else 0) = _
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
    split <;> simp

theorem dx_view (i) (f : BoardV K ι n) (a b) :
    fiber (dx G i f) a b = if i ∈ a then G.R i (fiber f (a.erase i) b) else 0 := by
  funext u
  simp [fiber,dx,ite_apply]
theorem dy_view (i) (f : BoardV K ι n) (a b) :
    fiber (dy G i f) a b = if i ∈ b then G.S i (fiber f a (b.erase i)) else 0 := by
  funext u
  simp [fiber,dy,ite_apply]

theorem dx_nil (i) : dx G i * dx G i = 0 := by
  apply by_fiber;intro f a b
  change fiber (dx G i (dx G i f)) a b = 0
  simp [dx_view]
theorem dy_nil (i) : dy G i * dy G i = 0 := by
  apply by_fiber;intro f a b
  change fiber (dy G i (dy G i f)) a b = 0
  simp [dy_view]

theorem dx_anti (i j) : dx G i * dx G j = -(dx G j * dx G i) := by
  by_cases h : i=j
  · subst j;simp [dx_nil]
  apply by_fiber;intro f a b
  change fiber (dx G i (dx G j f)) a b = -fiber (dx G j (dx G i f)) a b
  by_cases hi : i ∈ a <;> by_cases hj : j ∈ a <;>
    simp [dx_view,h,Ne.symm h,hi,hj,erase_right_comm,G.RR i j h]

theorem dy_anti (i j) : dy G i * dy G j = -(dy G j * dy G i) := by
  by_cases h : i=j
  · subst j;simp [dy_nil]
  apply by_fiber;intro f a b
  change fiber (dy G i (dy G j f)) a b = -fiber (dy G j (dy G i f)) a b
  by_cases hi : i ∈ b <;> by_cases hj : j ∈ b <;>
    simp [dy_view,h,Ne.symm h,hi,hj,erase_right_comm,G.SS i j h]

theorem dx_dy (i j) : dx G i * dy G j = dy G j * dx G i := by
  apply by_fiber;intro f a b
  change fiber (dx G i (dy G j f)) a b = fiber (dy G j (dx G i f)) a b
  by_cases hi : i ∈ a <;> by_cases hj : j ∈ b <;> simp [dx_view,dy_view,hi,hj,G.RS]

def axes : Axes K (BoardV K ι n) where
  X := gen (dx G)
  Y := gen (dy G)
  row := square_span (dx_anti G) (dx_nil G)
  col := square_span (dy_anti G) (dy_nil G)
  comm := by simpa using span_relation (X:=dx G) (Y:=dy G) (c:=(1:K)) (by simpa using dx_dy G)

end Clifford

end PermAllN.Wave93B
