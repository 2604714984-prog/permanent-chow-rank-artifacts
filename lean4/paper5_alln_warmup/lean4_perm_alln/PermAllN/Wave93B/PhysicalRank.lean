module
public import PermAllN.Wave93B.Intertwine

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

omit [Fintype I] [CharZero K] in
theorem lift_stack (e : Fin d ≃ ι) {f : Projection K I n j} (hf : Reads L f)
    {v} (hv : v ∈ stack ι (residualIdeal L P j)) :
    ∃ x ∈ amp d (valley L P j), extendF e f x = v := by
  have hu (u : Fin d) : ∃ x ∈ valley L P j, f x = (fun A => v (A,e u)) := by
    obtain ⟨_,⟨D,hD,rfl⟩,he⟩ := hv (e u)
    exact ⟨joint L j D,⟨⟨D,rfl⟩,vanish_iff.mp hD⟩,(hf D).trans he⟩
  choose x hx hx' using hu
  refine ⟨x,hx,?_⟩
  funext p
  change f (x (e.symm p.2)) p.1 = _
  rw [hx',e.apply_symm_apply]

variable [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (G : Pair K ι n) (e : Fin (Fintype.card ι) ≃ ι) (α β : Fin n → K)

omit [Nonempty ι] in
theorem physical_eq (h : TrueTable w L) (P : Finset I) (hj : j<n) :
    (rankTo L P (matQ G e α β) j : ℚ) =
    im (stack ι (residualIdeal L P j)) (doubleOp G α β) := by
  obtain ⟨f,hf⟩ := factor h j
  obtain ⟨g,hg⟩ := factor h (j+1)
  have hs : (output L P (matQ G e α β) j).map (extendF e g) =
      (stack ι (residualIdeal L P j)).map (doubleOp G α β) := by
    apply le_antisymm
    · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨_,extend_mem e hf hv,(intertwines G e α β hf hg hj hv).symm⟩
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨x,hx,rfl⟩ := lift_stack e hf hv
    exact ⟨_,⟨x,hx,rfl⟩,intertwines G e α β hf hg hj hx⟩
  rw [cost_projection e hg hj,hs]
  rfl

theorem actual_rank (h : TrueTable w L) (P : Finset I) (hj : j<n) :
    (rankTo L P (matQ G e α β) j : ℚ) ≤ (Fintype.card ι : ℚ)*maxR G L P (j+1) := by
  rw [physical_eq G e α β h P hj,maxR,incoming,mul_div_cancel₀ _ (by positivity)]
  exact peak_ge (D:=axes G) (blend_mem _ _) (blend_mem _ _) _

theorem physical_arm (h : TrueTable w L) (P : Finset I) {k : ℕ} (hk : k≤n) :
    (Fintype.card ι : ℚ) * earn (fun i => a L P i) (fun i => residual L P i) (maxR G L P) k +
      net L P (matQ G e α β) k ≤ (Fintype.card ι : ℚ)*width L k := by
  rw [matrix_sum P (matQ G e α β) h k,earn,mul_add]
  apply add_le_add_left
  apply add_le_add_right
  unfold seq deltaSum
  rw [sum_sub_distrib,mul_sub,mul_sum,mul_sum]
  push_cast
  apply sub_le_sub_left
  rw [sum_range_succ' (fun i => (Fintype.card ι : ℚ)*maxR G L P i),
    show maxR G L P 0 = 0 by rfl,mul_zero,add_zero]
  exact sum_le_sum fun i hi => actual_rank G e α β h P ((mem_range.mp hi).trans_le hk)

def kappa (L : I → Parent K n) (P : Finset I) (Q : OpMatrix K n d) (m l : ℕ) : ℚ :=
  -((net L P Q m : ℚ) + net L P Q l) / (d : ℚ)

theorem support_transfer (h : TrueTable w L) (hl : ∀ i t, L i t ≠ 0)
    (P : Finset I) (hs : ∀ i ∈ P, TwoCells (L i)) (hn : 10≤n)
    {m l : ℕ} (he : m+l=n) (ha : l=m+1 ∨ l=m+2) :
    targetCost n m + bonus n ≤
      (width L m : ℚ)+width L l + kappa L P (matQ G e α β) m l := by
  have hu := sparse_budget (accounts G h hl P hs (by omega)) hn he ha
  have h1 := physical_arm G e α β h P (show m≤n by omega)
  have h2 := physical_arm G e α β h P (show l≤n by omega)
  have hd : 0<(Fintype.card ι:ℚ) := by positivity
  apply le_of_mul_le_mul_left _ hd
  rw [kappa,mul_add,mul_add,mul_div_cancel₀ _ hd.ne']
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hu hd.le]

omit [CharZero K] in
theorem univ_net (L : I → Parent K n) (Q : OpMatrix K n d) (k : ℕ) :
    0 ≤ net L univ Q k := by
  apply sum_nonneg
  intro i _
  have hz : valley L univ i = ⊥ := by
    rw [eq_bot_iff]
    exact fun x hx => show x = 0 from funext fun t => hx.2 t (mem_univ _)
  have hu := Submodule.finrank_le (ker ((matStep L Q i).domRestrict (amp d (valley L univ i))))
  rw [amp_dim,show finrank K (valley L univ i) = 0 by rw [hz,finrank_bot],mul_zero] at hu
  have ht : loss L univ Q i = 0 := Nat.eq_zero_of_le_zero hu
  simp [ht]

omit [CharZero K] in
theorem univ_kappa (L : I → Parent K n) (Q : OpMatrix K n d) (m l : ℕ) :
    kappa L univ Q m l ≤ bonus n := by
  have h : 0 ≤ bonus n := by unfold bonus;split_ifs <;> norm_num
  refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)) h
  apply neg_nonpos.mpr
  exact_mod_cast add_nonneg (univ_net L Q m) (univ_net L Q l)


end Sparse

end PermAllN.Wave93B
