module

public import PermExit1.F3WitnessDim

set_option maxHeartbeats 530000
@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset MvPolynomial TensorProduct

variable {K : Type*} [Field K] {n d j p r : ℕ}
    (P : Parent K n) (n2 : 2 ≤ n) (w : Op K n d)

def times (j : ℕ) (h : d+j ≤ n) :
    Phi P j (by omega) →ₗ[K] Phi P (d+j) h :=
  ((layerMul (phi P d (by omega) w)).comp (Phi P j (by omega)).subtype).codRestrict _
    (fun x ↦ phi_mem_mul P d (by omega) h _ _ (mem_range_self _ _) x.property)

theorem timesQuad (h : d+j+2 ≤ n) (x : Phi P j (by omega)) (Q : J_phys K n n2) :
    times P w (j+2) h (quadPhi P n2 j (by omega) Q x) =
      quadPhi P n2 (d+j) h Q (times P w j (by omega) x) := by
  apply Subtype.ext
  apply embedLayer_injective
  change embedLayer (layerMul (phi P d _ w) (layerMul x.val (phi P 2 n2 Q.val))) =
    embedLayer (layerMul (layerMul (phi P d _ w) x.val) (phi P 2 n2 Q.val))
  simp only [embedLayer_layerMul,sqMul_assoc]

def freeTimes (j : ℕ) (h : d+j ≤ n) : MarkFree P j (by omega) →ₗ[K] MarkFree P (d+j) h :=
  TensorProduct.map LinearMap.id (times P w j h)

theorem timesExpand (h : d+j+2 ≤ n) (x : Phi P j (by omega)) (t : Cubes K n n2) :
    freeTimes P w (j+2) h (expandRel P n2 j (by omega) x t) =
    expandRel P n2 (d+j) h (times P w j (by omega) x) t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul f Q =>
    change f ⊗ₜ[K] times P w (j+2) h (quadPhi P n2 j (by omega) Q x) = _
    rw [timesQuad]
    rfl

theorem timesRel (h : d+j+2 ≤ n) :
    markRelations P n2 (j+2) (by omega) ≤
      (markRelations P n2 (d+j+2) h).comap (freeTimes P w (j+2) h) := by
  rw [markRelations]
  apply Submodule.span_le.mpr
  rintro y ⟨x,t,ht,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,timesExpand,markRelations]
  exact Submodule.subset_span ⟨_,_,ht,rfl⟩

theorem propagateMark (h : d+j+2 ≤ n) (f : Op K n 1) (v : Op K n (j+2))
    (hz : word P n2 (j+2) (by omega) f v.val = 0) :
    word P n2 (d+j+2) h f (w.val * v.val) = 0 := by
  rw [word_op] at hz
  have e := timesRel P n2 w h ((Submodule.Quotient.mk_eq_zero _).mp hz)
  change word P n2 (d+j+2) h f (mulOp w v).val = 0
  rw [word_op]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have q : (phi P (d+j+2) h).rangeRestrict (mulOp w v) =
      times P w (j+2) h ((phi P (j+2) (by omega)).rangeRestrict v) :=
    Subtype.ext (phi_mul (j := d) (k := j+2) P h w v)
  rw [q]
  exact e

theorem propagateTo (h : p ≤ n) (e : d+j = p) (lo : 2 ≤ j) (f : Op K n 1)
    (v : Op K n j) (hz : word P n2 j (by omega) f v.val = 0) :
    word P n2 p h f (w.val * v.val) = 0 := by
  subst p
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' lo
  exact propagateMark P n2 w h f v hz

def annihilates (e : ℕ) (h : e+2 ≤ n) (z : Op K n e) : Prop :=
  ∀ f : Op K n 1, phi P 1 (by omega) f = 0 → ∀ Q : J_phys K n n2,
    word P n2 (e+2) h f (z.val * Q.val.val) = 0

theorem killsSpace {e : ℕ} (h : e+d+2 ≤ n) (z : Op K n e)
    (hz : annihilates P n2 e (by omega) z)
    (u : Phi P (e+d) (by omega)) (hu : u ∈ witnessSpace P (e+d) (by omega) d z.val)
    (f : Op K n 1) (hf : phi P 1 (by omega) f = 0) (Q : J_phys K n n2) :
    markedWord P n2 (e+d+2) h f (quadPhi P n2 (e+d) h Q u) = 0 := by
  obtain ⟨v,hv,eq⟩ := hu
  let t : Op K n d := ⟨v,hv⟩
  have ue : u = (phi P (e+d) (by omega)).rangeRestrict (mulOp z t) := by
    apply Subtype.ext
    apply embedLayer_injective
    change slotMap P (mulOp z t).val = embedLayer u.val at eq
    exact eq.symm.trans (embed_phi P (e+d) (by omega) (mulOp z t)).symm
  rw [ue]
  have eQ : quadPhi P n2 (e+d) h Q ((phi P (e+d) (by omega)).rangeRestrict (mulOp z t)) =
      (phi P (e+d+2) h).rangeRestrict (mulOp (mulOp z t) Q.val) :=
    Subtype.ext (phi_mul P h (mulOp z t) Q.val).symm
  rw [eQ,← word_op,mulOp_val,mulOp_val,mul_right_comm,mul_comm _ t.val]
  exact propagateTo (j := e+2) P n2 t h (by omega) (by omega) f (mulOp z Q.val) (hz f hf Q)

theorem byAxis {e : ℕ} (h : e+2 ≤ n) (he : 2 ≤ e) (z : Op K n e)
    (hv : ∀ f, phi P 1 (by omega) f = 0 → word P n2 e (by omega) f z.val = 0) :
    annihilates P n2 e h z := by
  intro f hf Q
  rw [mul_comm]
  exact propagateTo P n2 Q.val h (by omega) he f z (hv f hf)

theorem byDet [CharZero K] (h : 3+2 ≤ n) (I J : Fin 3 → Fin n) :
    annihilates P n2 3 h ⟨det3 K false I J, detDegree I J⟩ := by
  intro f hf Q
  let D := det3 K false I J
  have all (q : Poly K n) (hq : q ∈ homogeneousSubmodule (Cell n) K 2) :
      word P n2 5 h f (D * q) = 0 := by
    rw [← homogeneousSubmodule_one_pow K 2, pow_two] at hq
    refine Submodule.mul_induction_on hq ?_ ?_
    · intro x hx y hy
      obtain ⟨c,hc⟩ := firstSymbol_surj (⟨x,hx⟩ : Op K n 1)
      have ec : x = ∑ g, c g • (X g : Poly K n) := by
        rw [← cellOp_sum] at hc
        simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,cellOp] using
          congrArg Subtype.val hc.symm
      rw [ec]
      simp only [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul]
      apply sum_eq_zero
      intro g _
      have ee := W2_all P n2 I J g f hf
      have e := propagateTo (j := 4) P n2 (⟨y,hy⟩ : Op K n 1) h rfl (by decide) f
        ⟨D * X g,ee.1⟩ (ee.2.1 (by omega))
      change word P n2 5 h f (y * (D * X g)) = 0 at e
      rw [mul_comm y,mul_assoc] at e
      rw [e,smul_zero]
    · intro x y hx hy
      rw [mul_add,map_add,hx,hy,add_zero]
  exact all Q.val.val Q.val.property

end PermExit1.F3
