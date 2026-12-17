module
public import PermAllN.Wave93B.Device

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Clifford
set_option maxHeartbeats 1600000

variable {K ι : Type*} [Field K]

def addCell (i j : Fin n) (x : Box n → K) (p : Box n) :=
  if i ∈ p.1 ∧ j ∈ p.2 then x (p.1.erase i,p.2.erase j) else 0

structure BoardIdeal (U : ℕ → Submodule K (Box n → K)) : Prop where
  homogeneous : ∀ j≤n, ∀ x ∈ U j, ∀ p, x p ≠ 0 → p.1.card=j ∧ p.2.card=j
  closed : ∀ j<n, ∀ x ∈ U j, ∀ i k, addCell i k x ∈ U (j+1)

def stack (ι : Type*) (U : Submodule K (Box n → K)) : Submodule K (BoardV K ι n) where
  carrier := {x | ∀ t, (fun p => x (p,t)) ∈ U}
  zero_mem' := fun _ => U.zero_mem
  add_mem' := fun {_ _} hx hy t => U.add_mem (hx t) (hy t)
  smul_mem' := fun c _ hx t => U.smul_mem c (hx t)

theorem size_stack [Fintype ι] (U : Submodule K (Box n → K)) :
    sz (stack ι U) = (Fintype.card ι : ℚ) * sz U := by
  let e : (ι → U) ≃ₗ[K] stack ι U := {
    toFun := fun f => ⟨fun p => (f p.2).val p.1,fun t => (f t).property⟩
    invFun := fun g t => ⟨fun p => g.val (p,t),g.property t⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }
  rw [sz,sz,← e.finrank_eq,Module.finrank_pi_fintype]
  simp

variable (G : Pair K ι n) {U : ℕ → Submodule K (Box n → K)}
theorem shifted [Fintype ι] (hu : BoardIdeal U) {j : ℕ} (hj : j<n)
    (i k) (f : BoardV K ι n) (hf : f ∈ stack ι (U j)) :
    (dx G i * dy G k) f ∈ stack ι (U (j+1)) := by
  classical
  intro t
  let a : Module.End K (ι → K) := G.R i * G.S k
  let g := fun p : Box n => fun u => addCell i k (fun r => f (r,u)) p
  have he (p : Box n) : fiber ((dx G i * dy G k) f) p.1 p.2 = a (g p) := by
    change fiber (dx G i (dy G k f)) p.1 p.2 = G.R i (G.S k (g p))
    rw [dx_view,dy_view]
    by_cases hi : i ∈ p.1 <;> by_cases hk : k ∈ p.2 <;>
      simp [g,addCell,hi,hk,← Pi.zero_def]
    rfl
  have eq : (fun p => ((dx G i * dy G k) f) (p,t)) =
      ∑ u, (a (Pi.single u 1) t) • addCell i k (fun r => f (r,u)) := by
    funext p
    change fiber ((dx G i * dy G k) f) p.1 p.2 t = _
    rw [he p]
    have hh : g p = ∑ u, g p u • Pi.single u (1:K) := by
      funext v;simp [Pi.single_apply,mul_ite]
    conv_lhs => rw [hh,map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply sum_congr rfl
    intro u _
    exact mul_comm _ _
  rw [eq]
  exact Submodule.sum_mem _ fun u _ => (U (j+1)).smul_mem _ (hu.closed _ hj _ (hf u) _ _)

theorem dx_kernel (i : Fin n) (f : BoardV K ι n) (h : dx G i f=0) (a)
    (ha : f a ≠ 0) : i ∈ a.1.1 := by
  by_contra he
  have e : fiber (dx G i f) (insert i a.1.1) a.1.2 = 0 := by rw [h];rfl
  rw [dx_view,ite_eq_left (mem_insert_self ..),erase_insert he] at e
  have g := G.R2 i (fiber f a.1.1 a.1.2)
  rw [e,map_zero] at g
  exact ha (congrFun g.symm a.2)

theorem dy_kernel (i : Fin n) (f : BoardV K ι n) (h : dy G i f=0) (a)
    (ha : f a ≠ 0) : i ∈ a.1.2 := by
  by_contra he
  have e : fiber (dy G i f) a.1.1 (insert i a.1.2) = 0 := by rw [h];rfl
  rw [dy_view,ite_eq_left (mem_insert_self ..),erase_insert he] at e
  have g := G.S2 i (fiber f a.1.1 a.1.2)
  rw [e,map_zero] at g
  exact ha (congrFun g.symm a.2)

theorem still_col {j : ℕ} (hu : BoardIdeal U) (hj : j≤n)
    (x : Module.End K (BoardV K ι n)) (hx : x ∈ gen (dx G))
    (f) (hf : f ∈ stack ι (U j)) (p : Box n × ι) (h : (p.1.2).card ≠ j) : x f p = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    have hh (a) : fiber f a p.1.2 = 0 := by
      funext t
      exact Classical.byContradiction (fun he => h (hu.homogeneous _ hj _ (hf t) (a,p.1.2) he).2)
    change fiber (dx G i f) p.1.1 p.1.2 p.2 = 0
    rw [dx_view,hh,map_zero,ite_self];rfl
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha,hb]
  | smul _ _ _ ha => simp [ha]

theorem on_ideal [Fintype ι] (hu : BoardIdeal U) :
    Layers (axes G) (fun j => stack ι (U j)) n := by
  constructor
  · intro j hj
    exact span_extends (X:=dx G) (Y:=dy G) (shifted G hu hj)
  · intro j hj W hw
    apply mask_ratio (fun a => a.1.1)
    · exact fun f hf a ha => (hu.homogeneous j hj _ (hw hf a.2) a.1 ha).1
    exact fun i => ⟨dx G i,gen_mem _ _,dx_kernel G i⟩
  · intro j hj W hw
    apply mask_ratio (fun a => a.1.2)
    · exact fun f hf a ha => (hu.homogeneous j hj _ (hw hf a.2) a.1 ha).2
    exact fun i => ⟨dy G i,gen_mem _ _,dy_kernel G i⟩
  intro j hj x hx
  apply mask_ratio (fun a => a.1.2)
  · rintro _ ⟨f,hf,rfl⟩ p he
    exact Classical.byContradiction fun h => he (still_col G hu hj.le x hx f hf p h)
  exact fun i => ⟨dy G i,gen_mem _ _,dy_kernel G i⟩

end Clifford

end PermAllN.Wave93B
