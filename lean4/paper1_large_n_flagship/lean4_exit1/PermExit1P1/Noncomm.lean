module

public import PermExit1P1.TraceLoss

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


variable {m : Type} [Fintype m] [DecidableEq m] {N d : ℕ}

def word (M : Fin N → Matrix m m ℂ) : (d : ℕ) → (Fin d → Fin N) → Matrix m m ℂ
  | 0, _ => 1
  | k+1, w => M (w 0) * word M k (fun i => w i.succ)

def monomialSign (e : Fin N → Bool) (w : Fin d → Fin N) :=
  ∏ i, signR (e (w i))

def randomSum (M : Fin N → Matrix m m ℂ) (e : Fin N → Bool) :=
  ∑ i, (signR (e i):ℂ) • M i

theorem orderedPower (M : Fin N → Matrix m m ℂ) (e : Fin N → Bool) (d : ℕ) :
    randomSum M e ^ d = ∑ w, (monomialSign e w:ℂ) • word M d w := by
  induction d with
  | zero => simp [monomialSign,word]
  | succ d ih =>
    rw [pow_succ',ih]
    conv_rhs => rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Fin N)),
      Fintype.sum_prod_type]
    rw [randomSum,Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,word,monomialSign,monomialSign,
      Fin.prod_univ_succ (n := d)]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,Complex.ofReal_mul]

theorem signCoefficient (w : Fin d → Fin N) :
    ∑ e, monomialSign e w =
      ∏ i, (1 + (-1:ℝ)^(univ.filter (fun j => w j = i)).card) := by
  let f (i : Fin N) (b : Bool) := (signR b)^(univ.filter (fun j => w j = i)).card
  have he (e) : monomialSign e w = ∏ i, f i (e i) := by
    unfold monomialSign f
    simp_rw [← prod_const]
    exact (prod_fiberwise' univ w (fun i => signR (e i))).symm
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  simp [f,signR]

theorem signCoefficientNonneg (w : Fin d → Fin N) :
    0 ≤ ∑ e, monomialSign e w := by
  rw [signCoefficient]
  refine prod_nonneg fun i _ => ?_
  have h (n : ℕ) : 0 ≤ 1 + (-1:ℝ)^n := by
    rcases Nat.even_or_odd n with he|he
    · rw [he.neg_one_pow];norm_num
    rw [he.neg_one_pow];norm_num
  exact h _

theorem wordContraction (M : Fin N → Matrix m m ℂ) (hm : ∀ i, contractive (M i))
    (w : Fin d → Fin N) : contractive (word M d w) := by
  intro x
  induction d with
  | zero => simp [word]
  | succ d ih =>
    rw [word,← mulVec_mulVec]
    exact (hm _ _).trans (ih _)

theorem contractiveTrace {A : Matrix m m ℂ} (ha : contractive A) :
    A.trace.re ≤ Fintype.card m := by
  have hi (i : m) : (A i i).re ≤ 1 := by
    have h := ha (Pi.single i 1)
    rw [mulVec_single_one] at h
    have e : energy (Pi.single i 1 : m → ℂ) = 1 := by
      unfold energy
      rw [sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    have e' : ‖A i i‖^2 ≤ energy (A.col i) :=
      single_le_sum (f := fun j => ‖A j i‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [e] at h
    exact (Complex.re_le_norm _).trans (by nlinarith)
  rw [Matrix.trace,show ∀ f : m → ℂ, (∑ i, f i).re = ∑ i, (f i).re from
    fun f => map_sum Complex.reCLM f _]
  simpa using sum_le_sum (s := univ) (fun i _ => hi i)

theorem orderedTraceBound (M : Fin N → Matrix m m ℂ) (hm : ∀ i, contractive (M i)) (d : ℕ) :
    ∑ e, (randomSum M e ^ d).trace.re ≤
      (Fintype.card m:ℝ) * ∑ e : Fin N → Bool, (∑ i, signR (e i))^d := by
  have eq (e : Fin N → Bool) :
      (∑ i, signR (e i))^d = ∑ w : Fin d → Fin N, monomialSign e w := by
    simpa only [prod_const,card_univ,Fintype.card_fin,monomialSign] using
      Fintype.prod_sum (fun _ : Fin d => fun i : Fin N => signR (e i))
  simp_rw [orderedPower,eq]
  simp only [trace_sum,trace_smul,smul_eq_mul]
  have re (f : (Fin d → Fin N) → ℂ) :
      (∑ w, f w).re = ∑ w, (f w).re := map_sum Complex.reCLM f _
  simp only [re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
  rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  rw [Finset.mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← Finset.sum_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (contractiveTrace (wordContraction M hm w))
    (signCoefficientNonneg w)

theorem evenTraceMoment (M : Fin N → Matrix m m ℂ) (hm : ∀ i, contractive (M i))
    (hN : 0 < N) (hd : 2 ≤ d) (he : Even d) :
    ∑ e, (randomSum M e ^ d).trace.re ≤
      (Fintype.card m:ℝ) * (2*Fintype.card (Fin N → Bool) * (√((d:ℝ)*N))^d) := by
  refine (orderedTraceBound M hm d).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h := realSignMoment hd' (by positivity : 0 < √((d:ℝ)*N))
    (fun _ : Fin N => (1:ℝ)) (by rw [Real.sq_sqrt (by positivity)];simp)
  simpa only [Real.rpow_natCast,linearSign,one_mul,he.pow_abs] using h

end Perm86.P1
