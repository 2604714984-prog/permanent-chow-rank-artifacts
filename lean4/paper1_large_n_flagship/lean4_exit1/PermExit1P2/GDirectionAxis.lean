module

public import PermExit1P2.GDirectionGrade

@[expose] public section
noncomputable section
namespace Perm86.P2.Ground
open Finset Module Submodule
open PermExit1 (Sq embedLayer embedLayer_apply embedLayer_layerMul embedLayer_sub embedLayer_ne
  embedLayer_injective layerMul sqMul sqMul_comm sqMul_singleton sqMul_assoc unit)
universe u
variable {K : Type u} [Field K] {m j s b : ℕ}
open PermExit1.F3 (graded Ambient pure pure_zero emptyPart present peel_apply absent
  Bpart multiples accumulated repeated)

theorem gradePure (i : Fin m) (Y : Space K m j) :
    PermExit1.F3.pure {i} (graded Y) = graded (piece Y i false) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hy.1
    refine ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    apply embedLayer_injective
    rw [map_zero]
    funext S
    rw [directionMask]
    by_cases h : i ∈ S
    · rw [ite_eq_left h]
      exact pure_zero hy S (by simpa)
    rw [ite_eq_right h]
    rfl
  rintro _ ⟨y,hy,rfl⟩
  have hh : y ∈ Y ∧ wordProject K j i y = 0 := hy
  refine ⟨⟨y,hh.1,rfl⟩,?_⟩
  rw [PermExit1.sq_expand (embedLayer y)]
  apply Submodule.sum_mem
  intro S _
  by_cases h : i ∈ S
  · have h0 := congrArg (fun z => embedLayer z S) hh.2
    rw [directionMask,ite_eq_left h,map_zero] at h0
    rw [h0,Pi.zero_apply,zero_smul]
    exact zero_mem _
  apply Submodule.smul_mem
  exact subset_span ⟨S,by simpa,rfl⟩

theorem gradeAxis (i : Fin m) (x : Layer K m 1) :
    embedLayer (wordProject K 1 i x) = site x i • unit K {i} := by
  funext S
  rw [directionMask]
  by_cases eq : S = {i}
  · subst S
    simp only [mem_singleton_self,ite_true,directionSite,Pi.smul_apply,smul_eq_mul,unit,mul_one]
  rw [Pi.smul_apply,unit,ite_eq_right eq,smul_zero]
  by_cases h : i ∈ S
  · rw [ite_eq_left h]
    apply embedLayer_ne
    intro hc
    obtain ⟨t,rfl⟩ := card_eq_one.mp hc
    exact eq (by rw [mem_singleton.mp h])
  rw [ite_eq_right h]

theorem activeAxis (i : Fin m) (X : Space K m 1) (active : ∃ x ∈ X, site x i ≠ 0) :
    ∃ c : Sq K (Fin m), emptyPart K i c = c ∧ unit K {i} + c ∈ graded X ∧
      c ∈ graded (absentImage X i) ∧
      ∀ y ∈ graded (absentImage X i), ∃ z ∈ graded (noSite X i), ∃ t : K, y = z + t • c := by
  obtain ⟨x,hx,unitx⟩ := active
  let a := (site x i)⁻¹ • x
  have ha := X.smul_mem (site x i)⁻¹ hx
  have val : site a i = 1 := inv_mul_cancel₀ unitx
  let c := emptyPart K i (embedLayer a)
  have e : unit K {i} + c = embedLayer a := by
    unfold c
    rw [gradeEmpty,away,LinearMap.sub_apply,LinearMap.id_apply,map_sub,gradeAxis,val,one_smul,
      add_sub_cancel]
  refine ⟨c,PermExit1.F3.emptyEmpty i _,⟨a,ha,e.symm⟩,⟨_,⟨a,ha,rfl⟩,(gradeEmpty i a).symm⟩,?_⟩
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  let t := site y i
  let z := y - t • a
  have tz : site z i = 0 := by
    change site y i - t * site a i = 0
    rw [val,mul_one]
    exact sub_self _
  have hz : wordProject K 1 i z = 0 := by
    apply embedLayer_injective
    rw [gradeAxis,tz,zero_smul,map_zero]
  refine ⟨embedLayer z,⟨z,⟨X.sub_mem hy (X.smul_mem t ha),hz⟩,rfl⟩,t,?_⟩
  have h : y = z + t • a := (sub_add_cancel y _).symm
  calc
    _ = embedLayer (away K 1 i (z + t • a)) := congrArg _ (congrArg _ h)
    _ = _ := by simp [map_add,map_smul,show away K 1 i z = z by simp [away,hz],c,gradeEmpty]

end Perm86.P2.Ground
