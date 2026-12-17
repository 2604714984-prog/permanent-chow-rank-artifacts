module

public import PermExit1P2.SwapCount

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Swap

variable {n k l : ℕ} {U S T : Flags n} {D : Finset (Flags n)} {i : Fin n}

theorem entropySplit {a b x y v w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 < v) (hw : 0 < w)
    (h : a*w=b*v) (hp : 0 < a+b) :
    (a+b)*phi ((x+y)/(a+b)) ≤ a*phi (x/a)+b*phi (y/b)+(v+w)/(v*w)*|x*w-y*v| := by
  have pa : 0 < a := by
    by_contra! l
    have q : a=0 := le_antisymm l ha
    rw [q,zero_mul] at h
    linarith [mul_pos (by linarith : 0 < b) hv]
  have pb : 0 < b := pos_of_mul_pos_left (h ▸ (mul_pos pa hw) : 0 < b*v) hv.le
  have f : a/(a+b) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hp).mpr (by linarith)⟩
  have e : 1-a/(a+b)=b/(a+b) := by field_simp;ring
  have g := phiMix f (div_nonneg hx ha) (div_nonneg hy hb)
  rw [mixMean,e,show a/(a+b)*(x/a)+b/(a+b)*(y/b)=(x+y)/(a+b) by field_simp] at g
  have i : x/a-y/b=(v+w)/(v*w)/(a+b)*(x*w-y*v) := by
    field_simp
    linarith only [congrArg (fun u => u*(b*x*w+a*y*v)) h]
  rw [i,abs_mul,abs_of_pos (by positivity : 0<(v+w)/(v*w)/(a+b))] at g
  apply (mul_le_mul_of_nonneg_left g hp.le).trans_eq
  field_simp

theorem Full.split (h : Full D U k l) (hi : i ∈ U) (hk : 0 < k) (hl : 0 < l)
    (f : Flags n → ℝ) (hf : ∀ S, 0 ≤ f S) :
    entropy D f ≤ entropy (inside D i) f + entropy (outside D i) f +
      (((k:ℝ)+l)/(k*l:ℝ))*flux (inside D i) (outside D i) f := by
  rcases D.eq_empty_or_nonempty with e|e
  · simp [e,entropy,inside,outside,flux]
  have z : volume (inside D i) f+volume (outside D i) f=volume D f :=
    sum_filter_add_sum_filter_not D (fun S => i ∈ S) f
  obtain ⟨u,v⟩ := h.splitCard hi
  have g := entropySplit
    (Nat.cast_nonneg (α:=ℝ) (inside D i).card)
    (Nat.cast_nonneg (α:=ℝ) (outside D i).card)
    (show 0 ≤ volume (inside D i) f from sum_nonneg fun _ _ => hf _)
    (show 0 ≤ volume (outside D i) f from sum_nonneg fun _ _ => hf _)
    (show (0:ℝ)<k by positivity) (show (0:ℝ)<l by positivity) v
    (by rw [u];exact_mod_cast card_pos.mpr e)
  rw [u,z] at g
  exact g.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.cross hi f) (by positivity)))

theorem Full.flat (h : Full D U k l) (a : k=0 ∨ l=0)
    (f : Flags n → ℝ) (hf : ∀ S, f S=0 ∨ f S=1) : entropy D f = 0 := by
  rcases D.eq_empty_or_nonempty with e|⟨S,hs⟩
  · simp [e,entropy]
  have sub (T : Flags n) (ht : T ∈ D) (V : Flags n) (hv : V ∈ D) : T ⊆ V := by
    intro i hi
    by_contra g
    have d := h.agree _ ht _ hv (mem_sdiff.mpr ⟨hi,g⟩)
    have e := card_pos.mpr (show (T ∩ U).Nonempty from ⟨i,mem_inter.mpr ⟨hi,d⟩⟩)
    have w := card_pos.mpr (show (U \ V).Nonempty from ⟨i,mem_sdiff.mpr ⟨d,g⟩⟩)
    rw [(h.count T ht).1] at e
    rw [(h.count V hv).2] at w
    omega
  have e : D={S} := eq_singleton_iff_unique_mem.mpr
    ⟨hs,fun T ht => Subset.antisymm (sub T ht S hs) (sub S hs T ht)⟩
  rcases hf S with m|m <;> simp [e,entropy,volume,m,phiZero,phiOne]

