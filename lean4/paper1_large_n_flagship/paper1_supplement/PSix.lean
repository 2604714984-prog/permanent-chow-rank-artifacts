import PTenRead

/-! The six positions with their specified directions. -/
noncomputable section
namespace Paper1.Interleaved
open Finset Module MvPolynomial PermExit1 LinearMap
universe u
set_option maxHeartbeats 1500000
variable {K : Type u} [Field K]

abbrev Input (K : Type u) [Field K] := Cell 10 → Op K 10 2

def joint (K : Type u) [Field K] : Input K →ₗ[K] Op K 10 3 where
  toFun x := ∑ g, mulOp (x g) (cellOp K g)
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c x := by simp [smul_sum]

theorem onto_joint [CharZero K] : Function.Surjective (joint K) := by
  intro p
  let x (g : Cell 10) : Op K 10 2 := diff (by decide : 1 ≤ 3) (cellOp K g) p
  refine ⟨(3 : K)⁻¹ • x,?_⟩
  have hx : joint K x = (3 : K) • p := by
    apply Subtype.ext
    change ((∑ g, mulOp (x g) (cellOp K g)) : Op K 10 3).val = (3 : K) • p.val
    rw [Submodule.coe_sum]
    have e := euler p
    norm_num at e
    refine (sum_congr rfl ?_).trans e
    intro g _
    change act (X g) p.val * X g = X g * pderiv g p.val
    rw [act_X,mul_comm]
  rw [map_smul,hx,inv_smul_smul₀ (by norm_num : (3:K) ≠ 0)]

def direction (K : Type u) [Field K] (r : Row) (g : Cell 10) : Op K 10 1 :=
  (r.2 : K) • cellOp K g

set_option maxRecDepth 4096 in
theorem joint_apply (x : Input K) :
    joint K x = (∑ g, mulOp (x g) (cellOp K g) : Op K 10 3) := by
  simp only [joint,LinearMap.coe_mk,AddHom.coe_mk]

theorem marked_tuple (l : List Row) (x : Input K) (i : Fin l.length) :
    tuple (joint K) true l x i =
    act (∑ g, mulOp (x g) (direction K (l.get i) g) : Op K 10 3).val
      (term ((l.get i).1.parent K)).val := by
  have eq : (∑ g, mulOp (x g) (direction K (l.get i) g) : Op K 10 3) =
      ((l.get i).2 : K) • joint K x := by
    rw [joint_apply,Finset.smul_sum]
    exact sum_congr rfl fun g _ => map_smul (mulOp (x g)) ((l.get i).2 : K) (cellOp K g)
  rw [eq]
  rfl

def a₀ : Ten := ⟨A,by decide,by decide⟩
def b₀ : Ten := ⟨B,by decide,by decide⟩
def c₀ : Ten := ⟨C',by decide,by decide⟩
def d₀ : Ten := ⟨D,by decide,by decide⟩
def rows : List Row := [(a₀,0),(b₀,1),(c₀,0),(d₀,1),(b₀,-1),(d₀,-1)]
def parents (K : Type u) [Field K] (i : Fin 6) := (rows.get i).1.parent K
def lifts (K : Type u) [Field K] (i : Fin 6) := direction K (rows.get i)

theorem cancel (K : Type u) [Field K] (g : Cell 10) :
    ∑ i, act (lifts K i g).val (term (parents K i)).val = 0 := by
  simp [Fin.sum_univ_succ,lifts,parents,rows,direction]

variable [CharZero K]
theorem extension (K : Type u) [Field K] [CharZero K] :
    T0 (Sum.elim (parents K) (Repeated.parents K (Repeated.pick (by decide : 2 ≤ 10)))) (by decide) :=
  Repeated.extended_cover (by decide) _ _ (cancel K)

theorem measured (K : Type u) [Field K] [CharZero K] :
    changes (LinearMap.id : Op K 10 3 →ₗ[K] Op K 10 3) false [] rows = [120,36,110,120,0,0] ∧
    changes (joint K) true [] rows = [0,120,0,120,0,0] ∧
    changes (LinearMap.id : Op K 10 3 →ₗ[K] Op K 10 3) false [] [(a₀,0),(c₀,0),(d₀,1)] =
      [120,116,120] := by
  have h : Function.Surjective (LinearMap.id : Op K 10 3 →ₗ[K] Op K 10 3) := Function.surjective_id
  rw [change_eq _ _ h,change_eq _ _ onto_joint,change_eq _ _ h]
  exact ⟨ordinary,marked,high_first.1⟩

end Paper1.Interleaved
