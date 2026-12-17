module

public import PermExit1.F3Extend
public import Mathlib.LinearAlgebra.TensorProduct.Map

set_option maxHeartbeats 400000
@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset TensorProduct
universe u v
variable {K : Type u} [Field K] {n p ℓ : ℕ} {ι : Type v}
    {L : ι → Parent K n} {n2 : 2 ≤ n}
    {a : EvalFamily L n2} {hp : p+2 = ℓ} {he : 1 ≤ ℓ ∧ ℓ < n}
    (B : HighData L n2 p ℓ hp he a)

abbrev Cubes (K : Type*) [Field K] (n : ℕ) (n2 : 2 ≤ n) :=
  Op K n 1 ⊗[K] ↥(J_phys K n n2)

def cubic (K : Type*) [Field K] (n : ℕ) (n2 : 2 ≤ n) :
    Cubes K n n2 →ₗ[K] Op K n 3 :=
  TensorProduct.lift (mulOp.compl₂ (J_phys K n n2).subtype)

abbrev MarkFree (P : Parent K n) (j : ℕ) (hj : j ≤ n) :=
  Op K n 1 ⊗[K] ↥(Phi P j hj)

def expandRel (P : Parent K n) (n2 : 2 ≤ n) (d : ℕ) (h : d+2 ≤ n)
    (u : Phi P d (Nat.le_of_add_right_le h)) : Cubes K n n2 →ₗ[K] MarkFree P (d+2) h :=
  TensorProduct.map LinearMap.id ((quadPhi P n2 d h).flip u)

def markRelations (P : Parent K n) (n2 : 2 ≤ n) :
    ∀ j (hj : j ≤ n), Submodule K (MarkFree P j hj)
  | 0, _ => ⊥
  | 1, _ => ⊥
  | d+2, h => Submodule.span K {v | ∃ u t, cubic K n n2 t = 0 ∧ expandRel P n2 d h u t = v}

instance markGroup (P : Parent K n) (j : ℕ) (hj : j ≤ n) :
    AddCommGroup (MarkFree P j hj) := Module.addCommMonoidToAddCommGroup K

abbrev MarkLayer (P : Parent K n) (n2 : 2 ≤ n) (j : ℕ) (hj : j ≤ n) :=
  MarkFree P j hj ⧸ markRelations P n2 j hj

def markedWord (P : Parent K n) (n2 : 2 ≤ n) (j : ℕ) (hj : j ≤ n) (f : Op K n 1)
    (v : Phi P j hj) : MarkLayer P n2 j hj :=
  (markRelations P n2 j hj).mkQ (f ⊗ₜ[K] v)

def derived {d : ℕ} (L : ι → Parent K n) (h : 1 ≤ d) :
    Op K n 1 →ₗ[K] Tuple L d →ₗ[K] Tuple L (d-1) :=
  LinearMap.mk₂ K (fun f y i ↦ diff h f (y i))
    (by intros; funext; simp) (by intros; funext; simp)
    (by intros; funext; simp) (by intros; funext; simp)

def HighData.delta (_B : HighData L n2 p ℓ hp he a) := derived L (by omega : 1 ≤ n-(p+2))
def HighData.derr := Submodule.map₂ B.delta ⊤ B.err
abbrev HighData.lastQuot := Tuple L (n-(p+2)-1) ⧸ B.derr

def derivedQuot (f : Op K n 1) : B.output →ₗ[K] B.lastQuot :=
  B.err.liftQ (B.derr.mkQ.comp (B.delta f)) (by
    intro x hx
    apply mem_ker.mpr
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.apply_mem_map₂ B.delta (Submodule.mem_top : f ∈ (⊤ : Submodule K _)) hx))

def deriveMap : Op K n 1 →ₗ[K] B.output →ₗ[K] B.lastQuot where
  toFun := derivedQuot B
  map_add' f g := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := B.err.mkQ_surjective y
    change B.derr.mkQ (B.delta (f+g) x) = B.derr.mkQ (B.delta f x) + B.derr.mkQ (B.delta g x)
    rw [map_add,LinearMap.add_apply,map_add]
  map_smul' c f := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := B.err.mkQ_surjective y
    change B.derr.mkQ (B.delta (c • f) x) = c • B.derr.mkQ (B.delta f x)
    rw [map_smul,LinearMap.smul_apply,map_smul]

def beforeQuot (x : a.columns p) : Cubes K n n2 →ₗ[K] Tuple L (n-(p+2)-1) :=
  TensorProduct.lift (B.delta.compl₂ ((tuple a (p+2) (by omega)).comp (B.actPack.μ₂.flip x)))

theorem beforeQuot_val (x : a.columns p) (t : Cubes K n n2) (i : ι) :
    (beforeQuot B x t i).val = act (cubic K n n2 t).val
      (act (a.e i p x).val (term (L i)).val) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht =>
    rw [map_add,Pi.add_apply,Submodule.coe_add,hs,ht,map_add,Submodule.coe_add,
      map_add,LinearMap.add_apply]
  | tmul f Q =>
    change act f.val (act (a.e i _ (B.actPack.μ₂ Q x)).val (term (L i)).val) =
      act (mulOp f Q.val).val _
    rw [(B.actPack.two Q x).1 i,mulOp_val,mulOp_val,mul_comm (a.e i p x).val,act_mul,act_mul]

theorem markDescend (i : B.high) (A : ExtWitness B i) :
    ∃ ψ : MarkLayer (L i) n2 (p+2) (by omega) →ₗ[K] B.lastQuot,
      ∀ f, (∀ w, ψ (markedWord (L i) n2 (p+2) (by omega) f w) = derivedQuot B f (A.val w)) ∧
      ∀ (Q : J_phys K n n2) (u : Phi (L i) p (by omega)), ψ (markedWord (L i) n2 (p+2) (by omega) f
        (quadPhi (L i) n2 p (by omega) Q u)) = derivedQuot B f (B.err.mkQ
          (tuple a (p+2) (by omega) (B.actPack.μ₂ Q
            (B.Hlift (insertAt L B.high p (by omega) i u)).val))) := by
  let g := TensorProduct.lift ((deriveMap B).compl₂ A.val)
  have h : markRelations (L i) n2 (p+2) (by omega) ≤ ker g := by
    rw [markRelations]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,t,ht,rfl⟩
    let x := (B.Hlift (insertAt L B.high p (by omega) i u)).val
    have e : g.comp (expandRel (L i) n2 p (by omega) u) =
        B.derr.mkQ.comp (beforeQuot B x) := by
      apply TensorProduct.ext'
      intro f Q
      change derivedQuot B f (A.val (quadPhi (L i) n2 p _ Q u)) = _
      rw [A.property Q u]
      rfl
    have hz : beforeQuot B x t = 0 := by
      funext k
      apply Subtype.ext
      rw [beforeQuot_val,ht,Submodule.coe_zero,map_zero]
      rfl
    apply mem_ker.mpr
    rw [← comp_apply,e,comp_apply,hz,map_zero]
  refine ⟨(markRelations (L i) n2 (p+2) (by omega)).liftQ g h, fun f ↦ ⟨fun w ↦ rfl,?_⟩⟩
  intro Q u
  exact congrArg (derivedQuot B f) (A.property Q u)

end PermExit1.F3
