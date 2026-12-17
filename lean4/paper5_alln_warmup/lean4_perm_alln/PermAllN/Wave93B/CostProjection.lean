module
public import PermAllN.Wave93B.SparseBudget
public import PermAllN.Wave93.MatrixTransfer

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Sparse
open Clifford
set_option maxHeartbeats 1600000

variable {K I ι : Type*} [Field K] [Fintype I] [CharZero K]
    {w : I → K} {L : I → Parent K n} {P : Finset I} {j d : ℕ}

abbrev Projection (K I : Type*) [Field K] (n j : ℕ) :=
  Ambient K I n j →ₗ[K] (Box n → K)

def Reads (L : I → Parent K n) (f : Projection K I n j) :=
  ∀ D, f (joint L j D) = readQ K n j D

omit [CharZero K] [Fintype I] in
theorem q_zero {D : Op K n j} (hd : D ∈ J K n j) : readQ K n j D = 0 := by
  have e : Board.polar K n j D = 0 := hd
  simp [readQ,coord,e]

theorem factor (h : TrueTable w L) (j : ℕ) : ∃ f : Projection K I n j, Reads L f := by
  let t := joint L j
  obtain ⟨s,hs⟩ := t.rangeRestrict.exists_rightInverse_of_surjective t.range_rangeRestrict
  obtain ⟨f,hf⟩ := ((readQ K n j).comp s).exists_extend
  refine ⟨f,?_⟩
  intro D
  have e : f (joint L j D) = readQ K n j (s (t.rangeRestrict D)) :=
    LinearMap.congr_fun hf (t.rangeRestrict D)
  rw [e,← sub_eq_zero,← map_sub]
  apply q_zero
  apply true_kernel h
  rw [mem_ker,map_sub,sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (t.rangeRestrict D))

variable {f : Projection K I n j}

omit [Fintype I] [CharZero K] in
theorem read_valley (hf : Reads L f) {x} (hx : x ∈ valley L P j) :
    f x ∈ residualIdeal L P j := by
  obtain ⟨⟨D,rfl⟩,hy⟩ := hx
  rw [hf]
  exact read_mem (vanish_iff.mpr hy)

omit [Fintype I] in
theorem valley_zero (hf : Reads L f) (hj : j≤n) {x} (hx : x ∈ valley L P j) :
    f x=0 ↔ x ∈ interRoot L P j := by
  constructor
  · intro he
    obtain ⟨⟨D,rfl⟩,hy⟩ := hx
    rw [hf] at he
    have hd : D ∈ J K n j := by
      rw [← coord_ker (Nat.add_sub_of_le hj),mem_ker]
      funext B
      have h : coord K n j (n-j) D (opp (opp B)) = 0 := congrFun he (opp B)
      rwa [opp_inv] at h
    exact ⟨⟨⟨D,hd⟩,rfl⟩,hy⟩
  rintro ⟨⟨D,rfl⟩,_⟩
  exact (hf D.val).trans (q_zero D.property)

def extendF (e : Fin d ≃ ι) (f : Projection K I n j) :
    (Fin d → Ambient K I n j) →ₗ[K] BoardV K ι n where
  toFun v p := f (v (e.symm p.2)) p.1
  map_add' := by intros;funext;simp
  map_smul' := by intros;funext;simp

omit [Fintype I] [CharZero K] in
theorem extend_mem (e : Fin d ≃ ι) (hf : Reads L f) {v} (hv : v ∈ amp d (valley L P j)) :
    extendF e f v ∈ stack ι (residualIdeal L P j) :=
  fun t => read_valley hf (hv (e.symm t))

theorem cost_projection (e : Fin d ≃ ι) {Q : OpMatrix K n d}
    {g : Projection K I n (j+1)} (hg : Reads L g) (hj : j<n) :
    rankTo L P Q j = finrank K ((output L P Q j).map (extendF e g)) := by
  let X := output L P Q j
  let B := radical L P (d:=d) j
  have h : X ⊓ ker (extendF e g) = X ⊓ B := by
    ext v
    refine and_congr_right fun hv => ?_
    have he := (mat_preserves L P Q j).1 hv
    change extendF e g v = 0 ↔ v ∈ B
    constructor
    · intro hz t
      apply (valley_zero hg hj (he t)).mp
      funext A
      have hh : g (v (e.symm (e t))) A = 0 := congrFun hz (A,e t)
      rwa [e.symm_apply_apply] at hh
    intro hb
    funext p
    exact congrFun ((valley_zero hg hj (he _)).mpr (hb (e.symm p.2))) p.1
  have hr := restrict_rank (extendF e g) X
  rw [rk,range_domRestrict,h] at hr
  have hu := Submodule.finrank_sup_add_finrank_inf_eq X B
  have ha := cost_add X B
  change cost X B = finrank K (X.map (extendF e g))
  omega

end Sparse

end PermAllN.Wave93B
