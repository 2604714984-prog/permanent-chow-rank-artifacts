module

public import PermExit1.F4Transform

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_Chi.Kernel
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def T (F : Poly K n) : Submodule K (Poly K n) :=
  Submodule.span K (Set.range fun p : Cell n × Cell n => X p.1 * pderiv p.2 F)

def total (K : Type u) [Field K] (n : ℕ) : (Fin n → K) →ₗ[K] K where
  toFun u := ∑ i, u i
  map_add' _ _ := sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

abbrev ZeroSum (K : Type u) [Field K] (n : ℕ) := ↥(ker (total K n))

def diagonal (F : Poly K n) : (ZeroSum K n × ZeroSum K n) →ₗ[K] Poly K n where
  toFun p := ∑ g : Cell n, (p.1.val g.1 + p.2.val g.2) • (X g * pderiv g F)
  map_add' x y := by simp [add_add_add_comm (x.1.val _) (y.1.val _), add_smul,sum_add_distrib,add_assoc,add_left_comm]
  map_smul' r p := by simp [smul_sum,smul_smul,mul_add]

def Y (F : Poly K n) := range (diagonal F)

instance finiteT (F : Poly K n) : Module.Finite K (T F) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))

instance finiteY (F : Poly K n) : Module.Finite K (Y F) :=
  LinearMap.finiteDimensional_range _

theorem inclusion (F : Poly K n) : Y F ≤ T F := by
  rintro _ ⟨p,rfl⟩
  exact (T F).sum_mem fun g _ => (T F).smul_mem _ (Submodule.subset_span ⟨(g,g),rfl⟩)

theorem tangent_image (F : Hom K n n) (hn : 1 ≤ n) :
    T F.val = Submodule.span K {p | ∃ v : Hom K n 1,
      ∃ u ∈ range ((diff hn).flip F), p = v.val * u.val} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact Submodule.subset_span ⟨⟨X a,isHomogeneous_X _ _⟩,_,⟨cellOp K b,rfl⟩,by
      change X a * pderiv b F.val = X a * act (X b) F.val
      rw [act_X]⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,_,⟨u,rfl⟩,rfl⟩
    obtain ⟨a,rfl⟩ := (linear K n).surjective v
    obtain ⟨b,rfl⟩ := firstSymbol_surj u
    change (linear K n a).val * act (linear K n b).val F.val ∈ T F.val
    simp only [linear_apply,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      act_X,sum_mul,smul_mul_assoc,mul_sum,mul_smul_comm]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    exact (T _).smul_mem _ (Submodule.subset_span ⟨(j,i),rfl⟩)

def addImages [Fintype ι] (S : ι → Submodule K (Poly K n)) :
    (∀ i, ↥(S i)) →ₗ[K] Poly K n where
  toFun x := ∑ i, (x i).val
  map_add' _ _ := sum_add_distrib
  map_smul' _ _ := (Finset.smul_sum ..).symm

abbrev Rel [Fintype ι] (S : ι → Submodule K (Poly K n)) := ↥(ker (addImages S))

abbrev family (S : Poly K n → Submodule K (Poly K n)) (L : ι → Parent K n) :=
  fun i => S (term (L i)).val

abbrev standard (S : Poly K n → Submodule K (Poly K n)) := fun s : SigmaN n => S (base K s)

def Delta [Fintype ι] (L : ι → Parent K n) := finrank K (Rel (family T L))
def delta [Fintype ι] (L : ι → Parent K n) := finrank K (Rel (family Y L))

theorem graded_tangent (F : Hom K n n) (hn : 1 ≤ n) :
    T F.val ≤ homogeneousSubmodule (Cell n) K n := by
  rw [tangent_image F hn]
  apply Submodule.span_le.mpr
  rintro _ ⟨v,u,_,rfl⟩
  have h := IsHomogeneous.mul (show v.val.IsHomogeneous 1 from v.property)
    (show u.val.IsHomogeneous (n-1) from u.property)
  rw [show 1 + (n-1) = n by omega] at h
  exact h

def sumT [Fintype ι] (L : ι → Parent K n) (hn : 1 ≤ n) :
    (∀ i, ↥(family T L i)) →ₗ[K] Hom K n n :=
  (addImages (family T L)).codRestrict _ (fun x =>
    Submodule.sum_mem _ fun i _ => graded_tangent _ hn (x i).property)

def sumY [Fintype ι] (L : ι → Parent K n) (hn : 1 ≤ n) :
    (∀ i, ↥(family Y L i)) →ₗ[K] Hom K n n :=
  (addImages (family Y L)).codRestrict _ (fun x =>
    Submodule.sum_mem _ fun i _ => graded_tangent _ hn (inclusion _ (x i).property))

theorem ker_sumT [Fintype ι] (L : ι → Parent K n) (hn : 1 ≤ n) :
    ker (sumT L hn) = ker (addImages (family T L)) := by
  ext1 x
  rw [mem_ker,mem_ker,← Subtype.val_inj]
  rfl

theorem ker_sumY [Fintype ι] (L : ι → Parent K n) (hn : 1 ≤ n) :
    ker (sumY L hn) = ker (addImages (family Y L)) := by
  ext1 x
  rw [mem_ker,mem_ker,← Subtype.val_inj]
  rfl

theorem images [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n) :
    (∀ i, family T L i = Submodule.span K {p | ∃ v : Hom K n 1,
      ∃ u ∈ range ((diff (show 1 ≤ n by omega)).flip (term (L i))), p = v.val * u.val}) ∧
    (∀ i, family Y L i = range (diagonal (term (L i)).val)) ∧
    Delta L = finrank K ↥(ker (sumT L (by omega))) ∧
    delta L = finrank K ↥(ker (sumY L (by omega))) := by
  rw [ker_sumT,ker_sumY]
  exact ⟨fun _ => tangent_image _ _,fun _ => rfl,rfl,rfl⟩

theorem twist_deriv (e : Equiv.Perm (Cell n)) (d : Cell n → Kˣ) (g : Cell n) (F : Poly K n) :
    pderiv (e g) (twist e d F) = (d g : K) • twist e d (pderiv g F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [twist]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add,smul_add]
  | mul_X a i ha =>
    rw [map_mul,pderiv_mul,ha,pderiv_mul,map_add,map_mul,map_mul,smul_add,smul_mul_assoc]
    congr 1
    by_cases h : i = g
    · subst i; simp [smul_eq_C_mul,mul_comm]
    · simp [smul_eq_C_mul,pderiv_X,h]

theorem twist_gen (e : Equiv.Perm (Cell n)) (d : Cell n → Kˣ) (g h : Cell n)
    (F : Poly K n) (r : Kˣ) :
    X (e h) * pderiv (e g) ((r : K) • twist e d F) =
      ((r : K) * (d g : K) / (d h : K)) • twist e d (X h * pderiv g F) := by
  rw [map_mul,twist_X,smul_mul_assoc,smul_smul,div_mul_cancel₀ _ (d h).ne_zero]
  change X (e h) * (pderiv (e g)).toLinearMap _ = _
  rw [map_smul]
  change X (e h) * ((r : K) • pderiv (e g) _) = _
  rw [twist_deriv,mul_smul_comm,mul_smul_comm,smul_smul]

theorem twist_T (e : Equiv.Perm (Cell n)) (d : Cell n → Kˣ) (F : Poly K n) (r : Kˣ) :
    (T F).map (changeVars e d).toLinearMap = T ((r : K) • twist e d F) := by
  rw [T,Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨⟨h,g⟩,rfl⟩,rfl⟩
    let S := T ((r : K) • twist e d F)
    have hu : X (e h) * pderiv (e g) ((r : K) • twist e d F) ∈ S :=
      Submodule.subset_span ⟨(e h,e g),rfl⟩
    rw [twist_gen] at hu
    exact (S.smul_mem_iff (by simp : (r : K) * (d g : K) / (d h : K) ≠ 0)).mp hu
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨h,g⟩,rfl⟩
    obtain ⟨h,rfl⟩ := e.surjective h
    obtain ⟨g,rfl⟩ := e.surjective g
    dsimp only
    rw [twist_gen]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,⟨(h,g),rfl⟩,rfl⟩)

def swap (o : Bool) (p : ZeroSum K n × ZeroSum K n) := if o then p.swap else p

theorem twist_diag (o : Bool) (d : Cell n → Kˣ) (F : Poly K n) (r : Kˣ)
    (p : ZeroSum K n × ZeroSum K n) :
    diagonal ((r : K) • twist (rotate o) d F) (swap o p) =
      (r : K) • twist (rotate o) d (diagonal F p) := by
  simp only [diagonal,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,smul_sum]
  rw [← Equiv.sum_comp (rotate o)]
  refine sum_congr rfl fun g _ => ?_
  rw [twist_gen,mul_div_cancel_right₀ _ (d g).ne_zero,smul_comm _ (r : K)]
  cases o
  · rfl
  · rw [add_comm (p.1.val _) (p.2.val _)]
    rfl

theorem twist_Y (o : Bool) (d : Cell n → Kˣ) (F : Poly K n) (r : Kˣ) :
    (Y F).map (changeVars (rotate o) d).toLinearMap = Y ((r : K) • twist (rotate o) d F) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨(r : K)⁻¹ • swap o p, by rw [map_smul,twist_diag, inv_smul_smul₀ r.ne_zero]; rfl⟩
  · rintro _ ⟨p,rfl⟩
    have he : swap o (swap o p) = p := by cases o <;> rfl
    exact ⟨_,⟨(r : K) • swap o p,rfl⟩,by
      change twist _ _ (diagonal F _) = _
      rw [map_smul,map_smul,← twist_diag,he]⟩

end PermExit1.F4_Chi.Kernel
