module
public import PermAllN.Wave93.TailOrtho

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

open MvPolynomial

variable [Fintype I] [DecidableEq I] {L : I → Parent K n} {w : I → K}

theorem on_tail (P : Finset I) {j} (hj : j ≤ n)
    {x : Ambient K I n j} (hx : ∀ i ∈ P, x i = 0) (y : Ambient K I n (n-j)) :
    pairing (fun i : ↥(univ \ P) => w i) hj (project (K := K) (univ \ P) x) (project (K := K) (univ \ P) y) =
    pairing w hj x y := by
  let T := univ \ P
  let f := fun i => w i * PermExit1.top hj (x i) (y i)
  change ∑ i : T, f i = ∑ i, f i
  rw [← sum_subtype T (fun i => Iff.rfl) f]
  refine sum_subset (subset_univ _) fun i hi hn => ?_
  have hi' : i ∈ P := by by_contra e; exact hn (mem_sdiff.mpr ⟨hi,e⟩)
  simp [f,hx i hi']

omit [DecidableEq I] in
theorem eval_pair (h : TrueTable w L) {j} (hj : j ≤ n) (D : Op K n j) (E : Op K n (n-j)) :
    pairing w hj (joint L j D) (joint L (n-j) E) =
      constantCoeff (act E.val (act D.val (target K n).val)) := by
  rw [← act_mul,mul_comm,← show PermExit1.eval w L = target K n from h]
  simp only [PermExit1.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,
    constantCoeff_smul,smul_eq_mul]
  change ∑ i, w i * PermExit1.top hj (joint L j D i) (joint L (n-j) E i) = _
  simp only [top_eq_mul, embed_joint, ← slotMap_mul]
  rfl

omit [DecidableEq I] in
theorem radical_test [CharZero K] (h : TrueTable w L) {j} (hj : j ≤ n)
    {x} (hx : x ∈ W L j) :
    x ∈ M L j ↔ ∀ y ∈ W L (n-j), pairing w hj x y = 0 := by
  constructor
  · exact fun he => ((W L (n-j)).mem_dualAnnihilator _).mp (orthogonal h hj ⟨x,he,rfl⟩)
  obtain ⟨D,rfl⟩ := hx
  intro ha
  let p : Hom K n (n-j) := ⟨_,act_homogeneous hj D (target K n)⟩
  have hp : p = 0 := (act_detect p).mp fun E =>
    (eval_pair h hj D E).symm.trans (ha _ ⟨E,rfl⟩)
  exact ⟨⟨D,show act D.val (target K n).val = 0 from congrArg Subtype.val hp⟩,rfl⟩


theorem paired_cost {U V : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A B : Submodule K U) (X Y : Submodule K V) (f : U →ₗ[K] Dual K V)
    (hy : Y ≤ X) (hx : ∀ u ∈ A, (∀ x ∈ X, f u x = 0) → u ∈ B)
    (hz : ∀ u ∈ A, ∀ y ∈ Y, f u y = 0) :
    finrank K A - finrank K B ≤ finrank K X - finrank K Y := by
  let g : U →ₗ[K] Dual K X := X.subtype.dualMap.comp f
  let D := Y.comap X.subtype
  have hd : finrank K D = finrank K Y := by
    rw [← dim_map (Submodule.subtype_injective X),show D.map X.subtype = Y from by
      rw [show D = Y.comap X.subtype by rfl,Submodule.map_comap_eq,Submodule.range_subtype,
        inf_eq_right.mpr hy]]
  have hk : A ⊓ ker g ≤ B := by
    intro x he
    exact hx _ he.1 fun y h => LinearMap.congr_fun (show g x = 0 from he.2) ⟨y,h⟩
  have hr : A.map g ≤ D.dualAnnihilator := by
    rintro _ ⟨x,ha,rfl⟩
    exact (D.mem_dualAnnihilator _).mpr fun y he => hz x ha y.val he
  have hu := Submodule.finrank_mono hr
  have hb := Submodule.finrank_mono hk
  have hs := Subspace.finrank_add_finrank_dualAnnihilator_eq D
  have h := restrict_rank g A
  rw [← range_domRestrict] at hu
  unfold rk at h
  omega


theorem residual_dual [CharZero K] (h : TrueTable w L) (P : Finset I) {j} (hj : j ≤ n) :
    residual L P j ≤ a L (univ \ P) (n-j) - b L (univ \ P) (n-j) := by
  let T := univ \ P
  let f := (pairing (fun i : T => w i) hj).comp (project (K := K) T)
  refine paired_cost (killed (W L j) P) (killed (M L j) P) ((W L (n-j)).map (project T))
    ((M L (n-j)).map (project T)) f (Submodule.map_mono (root_le L _)) ?_ ?_
  · intro x hx he
    exact ⟨(radical_test h hj hx.1).mpr (fun y hy =>
      (on_tail (w := w) P hj hx.2 y).symm.trans (he _ ⟨y,hy,rfl⟩)),hx.2⟩
  · rintro x hx _ ⟨_,⟨D,rfl⟩,rfl⟩
    apply (on_tail (w := w) P hj hx.2 _).trans
    obtain ⟨p,rfl⟩ := hx.1
    change pairing w hj (joint L j p) (joint L (n-j) D.val) = 0
    rw [eval_pair h,← act_mul,mul_comm,act_mul,
      show act D.val.val (target K n).val = 0 from D.property,map_zero,map_zero]


theorem residual_complements [CharZero K] (h : TrueTable w L) (P : Finset I) {j} (hj : j ≤ n) :
    residual L P j + residual L (univ \ P) (n-j) ≤ n.choose j ^ 2 := by
  have h₁ := residual_dual h P hj
  have h₂ := (prefix_equations h (univ \ P) (n-j)).2.1
  rw [Nat.choose_symm hj] at h₂
  have := (prefix_order L (univ \ P) (n-j)).1
  omega

end PermAllN.Wave93
