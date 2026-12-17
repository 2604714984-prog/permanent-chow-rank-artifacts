module
public import PermAllN.Extract

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

namespace Initial
variable {K : Type*} [Field K] {n : ℕ}

def w (e : Cell n) := e.1.val + n * e.2.val

theorem inj : Function.Injective (w (n := n)) := by
  intro e f h
  unfold w at h
  have he := congrArg (· % n) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e.1.isLt, Nat.mod_eq_of_lt f.1.isLt] at he
  rw [he] at h
  exact Prod.ext (Fin.ext he) (Fin.ext (Nat.eq_of_mul_eq_mul_left (Fin.pos e.1)
    (Nat.add_left_cancel h)))

theorem first (L : Parent K n) (hl : ∀ i, L i ≠ 0) :
    ∃ p : Fin n → Cell n, (∀ i, L i (p i) ≠ 0) ∧
      ∀ i e, L i e ≠ 0 → e ≠ p i → w (p i) < w e := by
  classical
  let F := fun i => univ.filter (fun e => L i e ≠ 0)
  have hn (i) : (F i).Nonempty := by
    obtain ⟨e,he⟩ := Function.ne_iff.mp (hl i)
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  choose p hp hmin using fun i => exists_min_image (F i) w (hn i)
  exact ⟨p,fun i => (mem_filter.mp (hp i)).2,fun i e he h =>
    lt_of_le_of_ne (hmin i e (mem_filter.mpr ⟨mem_univ _,he⟩)) (fun h' => h (inj h'.symm))⟩

def path (L : Parent K n) (p : Fin n → Cell n) (t : K) : Parent K n :=
  fun i e => L i e / L i (p i) * t ^ (w e - w (p i))

def d (L : Parent K n) (p : Fin n → Cell n) (t : K) (i : Fin n) :=
  (L i (p i) * t ^ w (p i))⁻¹

def pullback (A : Coeff K n) (t : K) : Coeff K n :=
  fun e f => A e f * t ^ (w e + w f)

theorem valid {A : Coeff K n} (h : Valid A) (t : K) : Valid (pullback A t) := by
  intro e f hr hc
  have hw : w (e.1,f.2) + w (f.1,e.2) = w e + w f := by unfold w; dsimp; omega
  simp only [pullback,hw,h e f hr hc,neg_mul]

theorem exists_good [CharZero K] (L : Parent K n) (hl : ∀ i, L i ≠ 0) :
    ∃ A : Coeff K n, Valid A ∧ Good (slotMap L (phys A).val) := by
  obtain ⟨p,hp,hmin⟩ := first L hl
  obtain ⟨A,hA,hg⟩ := Extract.exists_good (K := K) p
  have he : path L p 0 = mono K p := by
    funext i e
    by_cases h : e = p i
    · simp [path,mono,h,hp]
    by_cases hz : L i e = 0
    · simp [path,mono,hz,Ne.symm h]
    have ht := hmin i e hz h
    simp [path,mono,Ne.symm h,zero_pow (show w e - w (p i) ≠ 0 by omega)]
  rw [← he] at hg
  have hr (i e) : Reg (fun t => path L p t i e) := (Reg.const _).mul (Reg.param.pow _)
  obtain ⟨t,ht,hgood⟩ := choose_param _
    (reg_read (path L p) (fun _ => A) hr (fun _ _ => Reg.const _)) hg
  refine ⟨pullback A t,valid hA t,?_⟩
  have hd (i) : d L p t i ≠ 0 := inv_ne_zero (mul_ne_zero (hp i) (pow_ne_zero _ ht))
  have hs (i e) : path L p t i e = d L p t i * (L i e * t ^ w e) := by
    by_cases h : L i e = 0
    · simp [path,h]
    have hle : w (p i) ≤ w e := by
      by_cases hi : e = p i
      · rw [hi]
      exact (hmin i e h hi).le
    rw [path,d,pow_sub₀ _ ht hle]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  apply Good.reflect hd
  rw [read_eq,scale_assemble]
  rw [read_eq] at hgood
  have eq : kernel (path L p t) A =
      fun i j => d L p t i * d L p t j * kernel L (pullback A t) i j := by
    funext i j
    simp only [kernel,hs,pullback,pow_add,mul_sum]
    refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
    ring
  rwa [eq] at hgood

end Initial
end PermAllN
