module
public import PermAllN.Wave93.Polarize

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable {V P : Type*} [AddCommGroup V] [Module K V] [AddCommGroup P] [Module K P]
    (T : P →ₗ[K] Module.End K V) (hc : ∀ a b, Commute (T a) (T b))
    (U B : Submodule K V)

def brush : P →ₗ[K] U →ₗ[K] (V ⧸ B) where
  toFun r := (B.mkQ.comp (T r)).domRestrict U
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

def pre (q : P) := U ⊓ B.comap (T q)

theorem brush_zero (q : P) (x : U) : brush T U B q x = 0 ↔ T q x.val ∈ B := by
  change B.mkQ (T q x.val) = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero B

include hc in
theorem iter_map (q : P) (s : ℕ) :
    (iter T U s).map (T q) ≤ iter T (U.map (T q)) s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    rw [iter_add,spread,Submodule.map_iSup]
    apply iSup_le
    intro r
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have he : T q (T r x) = T r (T q x) := DFunLike.congr_fun (hc q r).eq x
    rw [he]
    exact spread_mem T r (ih ⟨x,hx,rfl⟩)

include hc in
theorem line_power (q r : P) (t : K) (ht : t ≠ 0) (x : V) (hx : x ∈ U)
    (hb : T (q + t • r) x ∈ B) (s : ℕ) :
    (T r ^ (s+1)) x ∈ iter T B s ⊔ U.map (T q ^ (s+1)) := by
  have base : T r x ∈ B ⊔ U.map (T q) := by
    have h₁ : T q x + t • T r x ∈ B := by
      simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] using hb
    have h₂ : t • T r x ∈ B ⊔ U.map (T q) := by
      exact Submodule.mem_sup.mpr ⟨_,h₁,-T q x,(U.map (T q)).neg_mem ⟨x,hx,rfl⟩,by abel⟩
    simpa only [inv_smul_smul₀ ht] using (B ⊔ U.map (T q)).smul_mem t⁻¹ h₂
  induction s with
  | zero => rw [zero_add,pow_one,pow_one]; exact base
  | succ s ih =>
    rw [pow_succ (T r),mul_apply_eq_comp]
    have he : (T r ^ (s+1)) (T q x) = T q ((T r ^ (s+1)) x) :=
      DFunLike.congr_fun ((hc r q).pow_left (s+1)).eq x
    have h₁ : (T r ^ (s+1)) (T (q + t • r) x) ∈ iter T B (s+1) := by
      suffices h : ∀ k : ℕ, (T r ^ k) (T (q + t • r) x) ∈ iter T B k from h _
      intro k
      induction k with
      | zero => exact hb
      | succ k u =>
        rw [pow_succ',mul_apply_eq_comp]
        exact spread_mem T r u
    rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,he] at h₁
    obtain ⟨a,ha,b,⟨z,hz,rfl⟩,h⟩ := Submodule.mem_sup.mp ih
    let S := iter T B (s+1) ⊔ U.map (T q ^ (s+1+1))
    have h₂ : T q ((T r ^ (s+1)) x) ∈ S := by
      rw [← h,map_add]
      exact Submodule.mem_sup.mpr ⟨_,spread_mem T q ha,_,⟨z,hz,by
        rw [pow_succ',mul_apply_eq_comp]⟩,rfl⟩
    have h₃ := S.sub_mem (show _ ∈ S from le_sup_left (b := U.map (T q ^ (s+1+1))) h₁) h₂
    rw [add_sub_cancel_left] at h₃
    simpa only [inv_smul_smul₀ ht] using S.smul_mem t⁻¹ h₃

variable [FiniteDimensional K V] [CharZero K]

include hc in
theorem GP (q : P) (hm : ∀ r, rk (brush T U B r) ≤ rk (brush T U B q)) (s : ℕ) :
    iter T (pre T U B q) (s+1) ≤ iter T B s ⊔ U.map (T q ^ (s+1)) := by
  apply polarize T hc
  intro r x hx
  let S := (iter T B s ⊔ U.map (T q ^ (s+1))).comap ((T r ^ (s+1)).domRestrict U)
  have h (t : K) : brush T U B (q + t • r) = brush T U B q + t • brush T U B r := by
    rw [map_add,map_smul]
  have ht (t : K) (hne : t ≠ 0) : ker (brush T U B q + t • brush T U B r) ≤ S := by
    rw [← h]
    intro z hz
    exact line_power T hc U B q r t hne z.val z.property ((brush_zero T U B _ _).mp hz) s
  have hk := specialize_kernel (brush T U B q) (brush T U B r)
    (fun t => by rw [← h]; exact hm _) S ht
  exact hk (show (⟨x,hx.1⟩ : U) ∈ ker (brush T U B q) from (brush_zero T U B _ _).mpr hx.2)

include hc in
theorem GP_plus (q : P) (hm : ∀ r, rk (brush T U B r) ≤ rk (brush T U B q)) (s : ℕ) :
    let F := iter T B
    let flag := U ⊓ (F (s+1)).comap (T q ^ (s+2))
    iter T (pre T U B q) (s+1) ≤ F s ⊔ flag.map (T q ^ (s+1)) := by
  intro F flag x hx
  have h : (pre T U B q).map (T q) ≤ B := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2
  have h₁ : T q x ∈ F (s+1) :=
    iter_mono T h _ (iter_map T hc (pre T U B q) q _ ⟨x,hx,rfl⟩)
  obtain ⟨a,ha,b,⟨z,hz,rfl⟩,he⟩ := Submodule.mem_sup.mp (GP T hc U B q hm s hx)
  refine Submodule.mem_sup.mpr ⟨a,ha,_,⟨z,⟨hz,?_⟩,rfl⟩,he⟩
  change (T q ^ (s+2)) z ∈ F (s+1)
  rw [pow_succ',mul_apply_eq_comp,eq_sub_of_add_eq' he,map_sub]
  exact (F (s+1)).sub_mem h₁ (spread_mem T q ha)

end PermAllN.Wave93
