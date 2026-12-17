module

public import PermExit1.F4Integral

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_T.T
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable {j : ℕ} {γ : Type*} {D : Finset ι} {L : ι → Parent K n}

structure Partition (D : Finset ι) (γ : Type*) where
  part : γ → Finset ι
  sub : ∀ a, part a ⊆ D
  cover : ∀ i ∈ D, ∃! a, i ∈ part a

def InternalDirectSum (L : ι → Parent K n) (hj : j ≤ n) (G : Partition D γ) :=
  iSupIndep fun a => Z L (G.part a) j hj

open scoped Classical in
theorem exists_project {G : Partition D γ} {hj : j ≤ n} (h : InternalDirectSum L hj G)
    (a : γ) : ∃ P : Hom K n j →ₗ[K] Hom K n j,
    (∀ x, P x ∈ Z L (G.part a) j hj) ∧
    ∀ b, ∀ x ∈ Z L (G.part b) j hj, P x = if b = a then x else 0 := by
  classical
  obtain ⟨U,hu,hc⟩ := (iSupIndep_def.mp h a).symm.exists_isCompl
  refine ⟨(Z L (G.part a) j hj).projection U hc.symm,
    Submodule.projection_apply_mem hc.symm,fun b x hx => ?_⟩
  split
  · subst b;exact Submodule.projection_apply_of_mem_left hc.symm hx
  · rename_i ne
    exact (Submodule.projection_apply_eq_zero_iff hc.symm).mpr ((show Z L (G.part b) j hj ≤ U from (le_iSup₂_of_le b ne le_rfl).trans hu) hx)

def projection {G : Partition D γ} {hj : j ≤ n} (h : InternalDirectSum L hj G) (a : γ) :=
  (exists_project h a).choose

variable [CharZero K]
theorem adjoint (P : Hom K n j →ₗ[K] Hom K n j) :
    ∃ A : Op K n j →ₗ[K] Op K n j, ∀ q p, actPair (A q) p = actPair q (P p) := by
  obtain ⟨e,he⟩ := pair_perfect K n j
  refine ⟨e.symm.toLinearMap.comp (P.dualMap.comp e.toLinearMap),fun q p => ?_⟩
  change constantCoeff (act (e.symm (P.dualMap (e q))).val p.val) = constantCoeff (act q.val (P p).val)
  rw [← he,← he,e.apply_symm_apply];rfl

theorem adjoint_term {P : Hom K n j →ₗ[K] Hom K n j} {A : Op K n j →ₗ[K] Op K n j}
    (ha : ∀ q p, actPair (A q) p = actPair q (P p))
    (F : Hom K n n) (hj : j ≤ n) (c : K)
    (hs : ∀ x ∈ range (polarMap F j hj), P x = c • x) (q : Op K n j) :
    act (A q).val F.val = c • act q.val F.val := by
  have h : diff hj (A q) F - c • diff hj q F = 0 := by
    apply (act_detect _).mp
    intro b
    have he := ha q (polarMap F j hj b)
    rw [hs _ (mem_range_self _ _),map_smul] at he
    change constantCoeff (act (A q).val (act b.val F.val)) =
      c • constantCoeff (act q.val (act b.val F.val)) at he
    rw [Submodule.coe_sub,Submodule.coe_smul_of_tower,diff_val,diff_val,map_sub,map_smul,
      map_sub,constantCoeff_smul,sub_eq_zero,← act_mul,← act_mul,mul_comm b.val,
      mul_comm b.val,act_mul,act_mul]
    exact he
  exact congrArg Subtype.val (sub_eq_zero.mp h)

theorem project_scalar {G : Partition D γ} {hj : j ≤ n} (h : InternalDirectSum L hj G)
    (a : γ) (guard : j+2 ≤ n)
    (next : Pspace K n (j+1) (by omega) ≤ Z L D (j+1) (by omega)) :
    ∃ c : K, ∀ x ∈ Pspace K n j hj, projection h a x = c • x := by
  classical
  let P := projection h a
  obtain ⟨A,ha⟩ := adjoint P
  let V := (act.flip (target K n).val).comp ((opSpace K n j).subtype.comp A)
  have hv (q) : V q = act (A q).val (target K n).val := rfl
  have hc : Closed V := by
    intro r s g t he
    rw [hv,hv,← act_X,← act_X,← act_mul,← act_mul,mul_comm (X t),mul_comm (X g)]
    let Q := mulOp (A r) (cellOp K t) - mulOp (A s) (cellOp K g)
    have eq (F : Poly K n) : act Q.val F = 0 ↔ act ((A r).val * X t) F =
        act ((A s).val * X g) F := by
      unfold Q;rw [Submodule.coe_sub,map_sub,LinearMap.sub_apply,sub_eq_zero];rfl
    apply (eq _).mp
    apply (mem_Ann _ (by omega) Q).mp
    apply (polar_inc _ _ _ _).mp next
    rw [mem_IF]
    intro i hi
    obtain ⟨b,hb,_⟩ := G.cover i hi
    have hs := adjoint_term ha (term (L i)) hj (if b = a then 1 else 0)
      (fun x hx => by
        have hp := (exists_project h a).choose_spec.2 b x
          ((show range (polarMap (term (L i)) j hj) ≤ Z L (G.part b) j hj from
            le_iSup₂_of_le i hb le_rfl) hx)
        change projection h a x = _
        simpa [projection,ite_smul] using hp)
    rw [eq,mul_comm,mul_comm (A s).val,act_mul,act_mul,hs,hs,map_smul,map_smul,
      ← act_mul,← act_mul,mul_comm (X t),mul_comm (X g),he]
  obtain ⟨c,he⟩ := integrate (by omega) guard V
    (fun q => act_homogeneous hj (A q) (target K n)) hc (by
      intro q Q hQ
      rw [hv,← act_mul,mul_comm,act_mul,(mem_Ann _ _ _).mp hQ,map_zero])
  refine ⟨c,?_⟩
  rintro _ ⟨b,rfl⟩
  apply sub_eq_zero.mp
  apply (act_detect _).mp
  intro q
  change actPair q (P (polarMap _ _ _ b) - c • polarMap _ _ _ b) = 0
  rw [map_sub,map_smul,← ha,sub_eq_zero]
  change constantCoeff (act (A q).val (act b.val (target K n).val)) =
    c • constantCoeff (act q.val (act b.val (target K n).val))
  rw [← act_mul,← act_mul,mul_comm _ b.val,mul_comm q.val,act_mul,act_mul,← hv,he,
    map_smul,constantCoeff_smul]

omit [CharZero K] in
theorem project_sum [Fintype γ] {G : Partition D γ} {hj : j ≤ n} (h : InternalDirectSum L hj G) :
    ∀ x ∈ Z L D j hj, (∑ a, projection h a x) = x := by
  classical
  let R := (∑ a, projection h a) - LinearMap.id
  have hr : Z L D j hj ≤ ker R := by
    apply iSup₂_le
    intro i hi x hx
    obtain ⟨b,hb,_⟩ := G.cover i hi
    have hxb : x ∈ Z L (G.part b) j hj := (show range (polarMap (term (L i)) j hj)
      ≤ Z L (G.part b) j hj from le_iSup₂_of_le i hb le_rfl) hx
    have he (a : γ) : projection h a x = if b = a then x else 0 :=
      (exists_project h a).choose_spec.2 b x hxb
    rw [mem_ker]
    simp [R,LinearMap.sum_apply,he]
  intro x hx
  have he := (mem_ker.mp (hr hx))
  unfold R at he
  rwa [LinearMap.sub_apply,LinearMap.sum_apply,id_apply,sub_eq_zero] at he

theorem nonzero_polar (K : Type u) [Field K] [CharZero K] (hj : j ≤ n) :
    ∃ x ∈ Pspace K n j hj, x ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro hz
  have ha : ∀ a, polarMap (target K n) j hj a = 0 := by
    intro a
    exact (show polarMap (target K n) j hj a ∈ (⊥ : Submodule K _) from
      hz ▸ (show polarMap (target K n) j hj a ∈ Pspace K n j hj from mem_range_self _ _))
  have he : (diff (Nat.sub_le n j)).flip (target K n) = 0 := by
    ext1 a
    have eq := congrArg Subtype.val (ha a)
    exact Subtype.ext eq
  have hr := (board_basis K n (n-j) (Nat.sub_le n j)).2
  rw [he,LinearMap.range_zero,finrank_bot] at hr
  exact (pow_ne_zero 2 (Nat.choose_pos (Nat.sub_le n j)).ne') hr.symm

theorem integrable [Fintype γ] {G : Partition D γ} {hj : j ≤ n}
    (guard : 1 ≤ j ∧ j+2 ≤ n) (direct : InternalDirectSum L hj G)
    (inc : Pspace K n j hj ≤ Z L D j hj ∧
      Pspace K n (j+1) (by omega) ≤ Z L D (j+1) (by omega)) :
    ∃! a, (∀ x ∈ Pspace K n j hj, projection direct a x = x) ∧
      ∀ b, b ≠ a → ∀ x ∈ Pspace K n j hj, projection direct b x = 0 := by
  classical
  obtain ⟨x,hx,hne⟩ := nonzero_polar K hj
  have hex : ∃ a, projection direct a x ≠ 0 := by
    by_contra! he
    exact hne ((project_sum direct x (inc.1 hx)).symm.trans (sum_eq_zero fun a _ => he a))
  obtain ⟨a,ha⟩ := hex
  obtain ⟨c,hc⟩ := project_scalar direct a guard.2 inc.2
  have hn : c ≠ 0 := fun h => ha (by rw [hc x hx,h,zero_smul])
  have sub : Pspace K n j hj ≤ Z L (G.part a) j hj := by
    intro y hy
    apply (Submodule.smul_mem_iff _ hn).mp
    rw [← hc y hy]
    exact (exists_project direct a).choose_spec.1 _
  refine ⟨a,⟨fun y hy => ((exists_project direct a).choose_spec.2 a y (sub hy)).trans
    (ite_eq_left rfl),fun b ne y hy => ((exists_project direct b).choose_spec.2 a y (sub hy)).trans
    (ite_eq_right ne.symm)⟩,fun b hb => ?_⟩
  exact by_contra fun ne => ha (hb.2 a (Ne.symm ne) x hx)

end PermExit1.F4_T.T
