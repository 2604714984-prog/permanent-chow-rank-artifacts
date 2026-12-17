module
public import PermAllN.Groups
public import PermAllN.Transfer

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

variable {K : Type*} [Field K] {n : ℕ}

def mono (K : Type*) [Field K] (p : Fin n → Cell n) : Parent K n :=
  fun i e => if p i = e then 1 else 0

theorem mono_kernel (p : Fin n → Cell n) (A : Coeff K n) (i j : Fin n) :
    kernel (mono K p) A i j = A (p i) (p j) := by
  simp [kernel,mono,mul_ite]

namespace Extract

def d (s : Picks n) (t : K) (e : Cell n) := if s e.1 = some e.2 then (1:K) else t
def raw (s : Picks n) (t : K) (e f : Cell n) :=
  if label s e = label s f then
    (if s e.1 = some e.2 then (1:K) else (t*t)⁻¹) else 0
def A (s : Picks n) (t : K) (e f : Cell n) :=
  raw s t e f - if e.1 = f.1 ∨ e.2 = f.2 then 0 else raw s t (e.1,f.2) (f.1,e.2)

theorem valid (s : Picks n) (t : K) : Valid (A s t) := by
  intro e f hr hc
  simp [A,hr,hc,Ne.symm hc]

def err (s : Picks n) (e f : Cell n) : K :=
  if e.1 = f.1 ∨ e.2 = f.2 then 0 else
    if s e.1 = some f.2 ∧ s f.1 = some e.2 then 1 else 0

theorem main (s : Picks n) (t : K) (ht : t ≠ 0) (e f : Cell n) :
    d s t e * d s t f * raw s t e f = if label s e = label s f then 1 else 0 := by
  by_cases he : s e.1 = some e.2 <;> by_cases hf : s f.1 = some f.2 <;>
    simp [d,raw,label,he,hf,mul_ite]
  split <;> field_simp

/-- On crossing columns, both other corners are unselected. -/
theorem residual (s : Picks n) (t : K) (e f : Cell n) :
    d s t e * d s t f * (if e.1 = f.1 ∨ e.2 = f.2 then 0 else
      raw s t (e.1,f.2) (f.1,e.2)) = t^2 * err s e f := by
  by_cases ha : e.1 = f.1 ∨ e.2 = f.2
  · simp [ha,err]
  push Not at ha
  obtain ⟨hr,hc⟩ := ha
  by_cases he : s e.1 = some f.2 <;> by_cases hf : s f.1 = some e.2 <;>
    simp [err,hr,hc,raw,label,he,hf]
  simp [d,he,hf,hc,Ne.symm hc,sq]

def path (p : Fin n → Cell n) (s : Picks n) (t : K) :=
  assemble fun i j => (if label s (p i) = label s (p j) then 1 else 0) -
    t^2 * err s (p i) (p j)

theorem pull (p : Fin n → Cell n) (s : Picks n) (t : K) (ht : t ≠ 0) :
    scale (d s t ∘ p) (slotMap (mono K p) (phys (A s t)).val) = path p s t := by
  rw [read_eq,scale_assemble]
  unfold path
  congr 1
  funext i j
  rw [mono_kernel, Function.comp_apply, Function.comp_apply, A,mul_sub,
    main s t ht,residual]

theorem exists_good [CharZero K] (p : Fin n → Cell n) :
    ∃ A : Coeff K n, Valid A ∧ Good (slotMap (mono K p) (phys A).val) := by
  obtain ⟨s,hs⟩ := picks_exist p
  have hz : Good (path p s (0:K)) := by
    have he : path p s (0:K) = Block.Q (fiber (label s ∘ p)) K := by
      simpa [path,Function.comp_def] using (group_read (K := K) (label s ∘ p))
    rw [he]
    exact squares_good _ none hs (fiber_part _)
  have hr (S) : Reg (fun t : K => path p s t S) :=
    reg_assemble (fun t i j => (if label s (p i) = label s (p j) then 1 else 0) -
        t^2 * err s (p i) (p j))
      (fun _ _ => (Reg.const _).sub ((Reg.param.pow 2).mul (Reg.const _))) S
  obtain ⟨t,ht,hg⟩ := choose_param _ hr hz
  rw [← pull p s t ht] at hg
  exact ⟨A s t,valid s t,hg.reflect fun i => by simp [d]; split; exact one_ne_zero; exact ht⟩

end Extract
end PermAllN
