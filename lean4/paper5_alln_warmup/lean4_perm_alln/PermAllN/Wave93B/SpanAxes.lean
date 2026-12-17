module
public import PermAllN.Wave93B.Axes

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Clifford
set_option maxHeartbeats 1600000

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {X Y : Fin n → Module.End K V}

def gen (X : Fin n → Module.End K V) := Submodule.span K (Set.range X)
theorem gen_mem (X : Fin n → Module.End K V) (i : Fin n) : X i ∈ gen X :=
  Submodule.subset_span ⟨i,rfl⟩

theorem span_relation {c : K} (h : ∀ i j, X i * Y j = c • (Y j * X i)) :
    ∀ x ∈ gen X, ∀ y ∈ gen Y, x*y=c • (y*x) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy;exact h i j
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add,add_mul,ha,hb,smul_add]
    | smul r a _ ha => rw [mul_smul_comm,smul_mul_assoc,ha,smul_comm r c]
  | zero => intros;simp
  | add a b _ _ ha hb =>
    intro y hy
    rw [add_mul,mul_add,ha y hy,hb y hy,smul_add]
  | smul r a _ ha =>
    intro y hy
    rw [smul_mul_assoc,mul_smul_comm,ha y hy,smul_comm r c]

theorem square_span (h : ∀ i j, X i * X j = -(X j * X i))
    (hz : ∀ i, X i * X i = 0) : ∀ x ∈ gen X, x*x=0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx;exact hz i
  | zero => simp
  | add a b ha hb ea eb =>
    have e := span_relation (X:=X) (Y:=X) (c:=(-1:K)) (by simpa using h) a ha b hb
    rw [neg_one_smul] at e
    rw [add_mul,mul_add,mul_add,ea,eb,e]
    simp
  | smul r a _ ha => rw [smul_mul_assoc,mul_smul_comm,ha];simp

theorem span_extends {U W : Submodule K V} (h : ∀ i j, ∀ v ∈ U, (X i * Y j) v ∈ W) :
    ∀ x ∈ gen X, ∀ y ∈ gen Y, U.map (x*y) ≤ W := by
  suffices ∀ x ∈ gen X, ∀ y ∈ gen Y, ∀ v ∈ U, (x*y) v ∈ W by
    rintro x hx y hy _ ⟨v,hv,rfl⟩
    exact this _ hx _ hy _ hv
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy;exact h i j
    | zero => intros;simp
    | add a b _ _ ha hb =>
      intro v hv
      rw [mul_add,LinearMap.add_apply]
      exact W.add_mem (ha _ hv) (hb _ hv)
    | smul r a _ ha =>
      intro v hv
      rw [mul_smul_comm,LinearMap.smul_apply]
      exact W.smul_mem _ (ha _ hv)
  | zero => intros;simp
  | add a b _ _ ha hb =>
    intro y hy v hv
    rw [add_mul,LinearMap.add_apply]
    exact W.add_mem (ha _ hy _ hv) (hb _ hy _ hv)
  | smul r a _ ha =>
    intro y hy v hv
    rw [smul_mul_assoc,LinearMap.smul_apply]
    exact W.smul_mem _ (ha _ hy _ hv)

end Clifford

end PermAllN.Wave93B
