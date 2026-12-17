module
public import PermAllN.Wave93B.Axes

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Clifford
set_option maxHeartbeats 1600000

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

variable {D : Axes K V} {x y : Module.End K V} {P Q : Submodule K V}

omit [FiniteDimensional K V] in
theorem killed (hx : x ∈ D.X) (hy : y ∈ D.Y) (h : P.map (x*y) ≤ Q) :
    P.map (x*y) ≤ held Q x ⊓ held Q y := by
  rintro _ ⟨v,hv,rfl⟩
  have hq := h (show (x*y) v ∈ P.map (x*y) from ⟨v,hv,rfl⟩)
  refine ⟨⟨hq,?_⟩,hq,?_⟩
  · change ((x*x)*y) v=0
    rw [D.row x hx]
    simp
  change (y*(x*y)) v=0
  rw [← mul_assoc,← D.comm x hx y hy,mul_assoc,D.col y hy]
  simp

theorem joint_kernel (hx : x ∈ D.X) (hy : y ∈ D.Y) (Q : Submodule K V) :
    sz (held Q x) + sz (held Q y) - sz (held (held Q x) y) ≤ sz Q - im Q (x*y) := by
  have hs : held Q x ⊔ held Q y ≤ held Q (x*y) := by
    apply sup_le
    · intro v hv
      refine ⟨hv.1,?_⟩
      rw [D.comm x hx y hy]
      change y (x v) = 0
      rw [mem_ker.mp hv.2,map_zero]
    intro v hv
    refine ⟨hv.1,?_⟩
    change x (y v) = 0
    rw [mem_ker.mp hv.2,map_zero]
  have h : sz (held Q x ⊔ held Q y) + sz (held Q x ⊓ held Q y) =
      sz (held Q x) + sz (held Q y) := by
    unfold sz
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (held Q x) (held Q y)
  have e : held Q x ⊓ held Q y = held (held Q x) y := by ext;simp [held];tauto
  rw [e] at h
  linarith only [h,null Q (x*y),sz_mono hs]

variable [Infinite K]
theorem peaks (D : Axes K V) (P Q : Submodule K V) :
    ∃ x ∈ D.X, ∃ y ∈ D.Y, im P (x*y)=peakK D P ∧ im Q (x*y)=peakK D Q ∧
      Best D.X Q x ∧ Best D.Y (held Q x) y := by
  classical
  obtain ⟨x₀,hx₀,y₀,hy₀,h₀⟩ := peak_attained D P
  obtain ⟨x₁,hx₁,y₁,hy₁,h₁⟩ := peak_attained D Q
  obtain ⟨x,hx,ha⟩ := select_op D.X {P.map y₀,Q.map y₁,Q}
  obtain ⟨y,hy,hb⟩ := select_op D.Y {P.map x,Q.map x,held Q x}
  have aux (U : Submodule K V) (u v : Module.End K V) (hu : u ∈ D.X) (hv : v ∈ D.Y)
      (he : im U (u*v)=peakK D U) (h : Best D.X (U.map v) x) (g : Best D.Y (U.map x) y) :
      im U (x*y)=peakK D U := by
    apply le_antisymm (peak_ge hx hy _)
    rw [← he,im_mul]
    apply (h u hu).trans
    rw [← im_mul,D.comm x hx v hv,D.comm x hx y hy,im_mul,im_mul]
    exact g v hv
  exact ⟨x,hx,y,hy,aux P x₀ y₀ hx₀ hy₀ h₀ (ha _ (by simp)) (hb _ (by simp)),
    aux Q x₁ y₁ hx₁ hy₁ h₁ (ha _ (by simp)) (hb _ (by simp)),ha _ (by simp),hb _ (by simp)⟩

theorem col_size {j : ℕ} (hx : x ∈ D.X) (hy : y ∈ D.Y)
    (h : ∀ a ∈ D.X, P.map (a*y) ≤ Q) (ht : Proportion D.X (held Q y) n j) :
    n * im P (x*y) ≤ j * sz (held Q y) := by
  classical
  obtain ⟨a,ha,hb⟩ := select_op D.X {P.map y,held Q y}
  have sub : P.map (a*y) ≤ held (held Q y) a :=
    fun _ hv => ⟨(killed ha hy (h _ ha) hv).2,(killed ha hy (h _ ha) hv).1.2⟩
  apply le_trans _ (ht a (hb _ (by simp)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (sz_mono sub)
  change im P (x*y) ≤ im P (a*y)
  rw [im_mul,im_mul]
  exact hb _ (by simp) x hx

omit [Infinite K] in
theorem dimension_calc {n j a b c p q : ℚ} (hn : 0<n) (hj : 0≤j) (hm : j≤n)
    (hx : n*a ≤ j*q) (hi : n*c ≤ j*a) (hp : p≤c) (hy : n*p ≤ j*b)
    {w : ℚ} (hh : a+b-c ≤ q-w) :
    n^2*p ≤ j^2*q ∧ (2*n-j)*p ≤ j*(q-w) := by
  have he := (mul_le_mul_of_nonneg_left hp hn.le).trans hi
  constructor
  · linarith only [mul_le_mul_of_nonneg_left he hn.le,mul_le_mul_of_nonneg_left hx hj]
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hm),
    mul_le_mul_of_nonneg_left hy hn.le,mul_le_mul_of_nonneg_left hi hj,
    mul_le_mul_of_nonneg_left hh (mul_nonneg hn.le hj)]

theorem two_bounds {U : ℕ → Submodule K V} (h : Layers D U n) {j : ℕ} (hj : j+1<n) :
    (n:ℚ)^2 * peakK D (U j) ≤ ((j+1:ℕ):ℚ)^2 * sz (U (j+1)) ∧
    (2*(n:ℚ)-((j+1:ℕ):ℚ))*peakK D (U j) ≤
      ((j+1:ℕ):ℚ)*(sz (U (j+1))-peakK D (U (j+1))) := by
  obtain ⟨x,hx,y,hy,he,hf,ha,hb⟩ := peaks D (U j) (U (j+1))
  rw [← he,← hf]
  apply dimension_calc (by exact_mod_cast (show 0<n by omega)) (by positivity)
    (by exact_mod_cast hj.le) (h.alongX _ hj.le _ le_rfl x ha)
    (h.alongY _ hj.le _ inf_le_left y hb) _
    (col_size hx hy (fun _ hu => h.extendsTo j (by omega) _ hu y hy)
      (h.alongX _ hj.le _ inf_le_left)) (joint_kernel hx hy _)
  apply sz_mono
  intro v hv
  have e := killed hx hy (h.extendsTo j (by omega) _ hx _ hy) hv
  exact ⟨e.1,e.2.2⟩

end Clifford

end PermAllN.Wave93B
