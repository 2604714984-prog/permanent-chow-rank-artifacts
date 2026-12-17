module

public import PermExit1P2.OrderSlices

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s b t : ℕ} {c : ℝ}

namespace Initial

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
    {Y : Space K n A.s} {v : Cursor K n A.s} {R : Flags n} {r : History n}

def branch (i : Fin n) (F : Cursor K n s → ℝ) (v : Cursor K n s) :=
  mixMean v.fraction (F (move v i true)) (F (move v i false))

def answers (A : LocalInput I L n2) (Y : Space K n A.s) :
    History n → (Cursor K n A.s → ℝ) →ₗ[ℝ] ℝ
  | [] => LinearMap.proj (start A Y)
  | i::p => (answers A Y p).comp ({
      toFun := branch i
      map_add' := by intro f g;funext v;simp [branch,mixMean];ring
      map_smul' := by intro a f;funext v;simp [branch,mixMean];ring } : (Cursor K n A.s → ℝ) →ₗ[ℝ] (Cursor K n A.s → ℝ))

theorem answerStep (i : Fin n) (F : Cursor K n A.s → ℝ) :
    answers A Y (i::r) F = answers A Y r (branch i F) := by
  rw [answers];rfl

theorem answerConst (a : ℝ) : answers A Y r (fun _ => a) = a := by
  induction r with
  | nil => rw [answers];rfl
  | cons i p ih =>
    rw [answerStep,show branch i (fun _ : Cursor K n A.s => a) =
      fun _ => a by funext;unfold branch mixMean;ring,ih]

theorem answerMono (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (hr : r ∈ orders n t) (ht : t ≤ horizon n) {F G : Cursor K n A.s → ℝ}
    (h : ∀ v, Regular A r.toFinset v → F v ≤ G v) :
    answers A Y r F ≤ answers A Y r G := by
  induction t generalizing r F G with
  | zero =>
    have e : r = [] := by simpa [orders] using hr
    subst r
    rw [answers]
    exact h _ (initial A Y)
  | succ k ih =>
    obtain ⟨u,hu,o⟩ := mem_biUnion.mp hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp o
    rw [answerStep,answerStep]
    refine ih hu (by omega) (fun v hv => ?_)
    obtain ⟨a,d,_⟩ := hv.range p (by rw [(ordered u hu).2.2.1];omega)
    have next := hv.next laws (by omega) i (mem_compl.mp hi)
    have q : 0 ≤ v.fraction := by unfold Cursor.fraction;positivity
    have f : (0:ℝ)<v.m := by exact_mod_cast (show 0 < v.m by omega)
    have z : v.fraction ≤ 1 := (div_le_one f).mpr
      (by exact_mod_cast (show v.occupation ≤ v.m by omega))
    rw [List.toFinset_cons] at h
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ (next true)) q)
      (mul_le_mul_of_nonneg_left (h _ (next false)) (sub_nonneg.mpr z))

variable {V : Type u}

theorem expectAdd (e : (V → ℝ) →ₗ[ℝ] ℝ) (F G : V → ℝ) :
    e (fun v => F v+G v) = e F+e G := map_add e F G

theorem expectSub (e : (V → ℝ) →ₗ[ℝ] ℝ) (F G : V → ℝ) :
    e (fun v => F v-G v) = e F-e G := map_sub e F G

theorem expectScale (e : (V → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) (F : V → ℝ) :
    e (fun v => a*F v) = a*e F := map_smul e a F

theorem expectAvg (e : (V → ℝ) →ₗ[ℝ] ℝ) (R : Flags n) (F : V → Fin n → ℝ) :
    avg R (fun i => e (fun v => F v i)) = e (fun v => avg R (F v)) := by
  have w : (fun v => avg R (F v)) =
      (R.card:ℝ)⁻¹ • ∑ i ∈ R, (fun v => F v i) := by
    funext v
    simp only [avg,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,div_eq_inv_mul]
  rw [w,map_smul,map_sum,avg,smul_eq_mul,div_eq_inv_mul]

