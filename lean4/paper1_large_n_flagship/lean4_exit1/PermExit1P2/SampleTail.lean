module

public import PermExit1P2.SamplingLaw
public import PermExit1P2.Uniform

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable {d : ℝ}

theorem urnZero (t k l : ℕ) : urn t k l (fun _ => 0) = 0 := by
  induction t generalizing k l with
  | zero => rfl
  | succ t ih => cases k <;> cases l <;> simp [urn,ih]

theorem hyperEventBound {h t : ℕ} (hn : 0 < n) (hh : h ≤ n) (ht : t ≤ n)
    (hd : 0 < d) (f : ℕ → ℝ)
    (hf : ∀ i, f i ≤ if d*n ≤ |(i:ℝ)-t*h/(n:ℝ)| then 1 else 0) :
    hyperMean n h t f ≤ 2*exp (-(d^2)*n) := by
  have h₁ := urn_add_le t h (n-h) f
    (fun i => if d*n ≤ |(i:ℝ)-t*h/(n:ℝ)| then 1 else 0)
    (fun _ => 0) (fun i => by simpa using hf i)
  rw [urnZero,add_zero] at h₁
  apply h₁.trans
  obtain ⟨a,b⟩ := hypergeomStrong n h t hn hh ht (d*n) (by positivity)
  by_cases z : t=0
  · exact (a z).le.trans (by positivity)
  apply (b (Nat.pos_of_ne_zero z)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp,div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero z : (0:ℝ)<t)]
  have g : (t:ℝ) ≤ n := by exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ d^2*n),sq_nonneg (d*n)]

theorem binGap {y q : ℝ} (hy : 0 < y) (hu : y < 1) (hd : 0 < d)
    (gap : y+d ≤ q) (hn : 0 < n) :
    binEvent n y (⌊q*n⌋₊ < ·) ≤ (d^2)⁻¹*(n:ℝ)⁻¹ := by
  let S : Finset (Fin n) := univ
  have e : S.card = n := by simp [S]
  let f := fun T : Finset (Fin n) => if ⌊q*n⌋₊+1 ≤ T.card then (1:ℝ) else 0
  have h : bernOver S y f = binEvent n y (⌊q*n⌋₊ < ·) := by
    unfold f
    rw [bernTail,e]
    unfold binEvent
    apply sum_congr rfl
    intro i _
    split <;> split <;> first | rfl | omega
  have a : bernOver S y (fun T => f T*(d*n)^2) ≤
      bernOver S y (fun T => ((T.card:ℝ)-y*n)^2) := by
    apply bernMono S hy.le hu.le
    intro T _
    unfold f
    split
    · next ht =>
      rw [one_mul]
      have g : q*n < (T.card:ℝ) := (Nat.lt_floor_add_one _).trans_le
        (by exact_mod_cast ht)
      apply pow_le_pow_left₀ (by positivity)
      linarith [mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg (α:=ℝ) n)]
    · rw [zero_mul];exact sq_nonneg _
  have b : bernOver S y (fun T => f T*(d*n)^2) = bernOver S y f*(d*n)^2 := by
    simp only [bernOver,sum_mul,mul_assoc]
  rw [b,h,bernVariance,e,sub_self,zero_pow (by decide),add_zero] at a
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (d*n)^2)
  apply a.trans
  rw [show (d^2)⁻¹*(n:ℝ)⁻¹*(d*n)^2 = n by field_simp]
  exact mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_right hy.le
    (by linarith)).trans hu.le)

def tailEnvelope (n : ℕ) (d : ℝ) :=
  6*((n:ℝ)*exp (-(d^2)*n)) + (d^2)⁻¹*(n:ℝ)⁻¹

def sampleRates (x d : ℝ) : SampleRates := ⟨x+d,x+8*d,8*d⟩

theorem sampleTailBound {x : ℝ} (hx : 0 < x) (hd : 0 < d) (he : x+32*d=1/2)
    (hn : 0 < n) (large : 1 ≤ d*n) (k : ℕ)
    (hk : |(k:ℝ)/n-1/2| ≤ d) :
    sampleFailure n k (x+d) (x+8*d) (8*d) ≤ tailEnvelope n d := by
  let t := ⌊(1-8*d)*n⌋₊
  let c := 2*exp (-(d^2)*n)
  have pn : (0:ℝ)<n := by positivity
  have up : (t:ℝ) ≤ (1-8*d)*n := Nat.floor_le (mul_nonneg (by linarith) pn.le)
  have ht : t ≤ n := by
    have h : (t:ℝ) ≤ n := up.trans (mul_le_of_le_one_left pn.le (by linarith))
    exact_mod_cast h
  obtain ⟨lo,hi⟩ := abs_le.mp hk
  have kl : 7/16 ≤ (k:ℝ)/n := by linarith
  have ku : (k:ℝ)/n ≤ 9/16 := by linarith
  have kn : k ≤ n := by exact_mod_cast (div_le_one pn).mp (ku.trans (by norm_num))
  have first : (∑ l ∈ range (t+1), hyperMean n k l fun i =>
      if ((k:ℝ)-i)/((n:ℝ)-l) ∈ Set.Icc (1/4:ℝ) (3/4) then 0 else 1) ≤
      ∑ _l ∈ range (t+1), c := by
    apply sum_le_sum
    intro l hl
    have hl' := Nat.le_of_lt_succ (mem_range.mp hl)
    have e : (l:ℝ) ≤ t := by exact_mod_cast hl'
    have p : 0 < (n:ℝ)-l := by linarith
    apply hyperEventBound hn kn (hl'.trans ht) hd
    intro i
    have u : ((n:ℝ)-l)*(k/(n:ℝ)) = k-l*k/(n:ℝ) := by field_simp
    split
    · split <;> norm_num
    · next bad =>
      rw [ite_eq_left]
      by_contra! g
      obtain ⟨a,b⟩ := abs_lt.mp g
      apply bad
      exact ⟨(le_div_iff₀ p).mpr (by linarith [mul_le_mul_of_nonneg_left kl p.le]),
        (div_le_iff₀ p).mpr (by linarith [mul_le_mul_of_nonneg_left ku p.le])⟩
  have second : hyperMean n (n-k) t (fun i => if i < ⌊(x+8*d)*n⌋₊ then 1 else 0) ≤ c := by
    apply hyperEventBound hn (Nat.sub_le _ _) ht hd
    intro i
    split
    · next h =>
      have a : (i:ℝ) ≤ (x+8*d)*n := (by exact_mod_cast h.le :
        (i:ℝ) ≤ ⌊(x+8*d)*n⌋₊).trans (Nat.floor_le (by positivity))
      have b := Nat.lt_floor_add_one ((1-8*d)*n)
      change _ < (t:ℝ)+1 at b
      have u : (t:ℝ)*↑(n-k:ℕ)/n = t-t*(k/(n:ℝ)) := by
        rw [Nat.cast_sub kn]
        field_simp
      have lt : (t:ℝ) ≤ n := by exact_mod_cast ht
      rw [ite_eq_left]
      apply le_abs.mpr
      right
      linarith only [a,b,large,u,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) t),
        mul_le_mul_of_nonneg_right lt hd.le,congrArg (fun w => w*(n:ℝ)) he]
    · split <;> norm_num
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at first
  have g := binGap (by positivity : 0 < x+d) (by linarith) hd (by linarith : x+d+d ≤ x+8*d) hn
  have v : (t:ℝ)+1+1 ≤ 3*n := by
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn,show (t:ℝ) ≤ n by exact_mod_cast ht]
  have w := mul_le_mul_of_nonneg_right v (by unfold c;positivity : 0 ≤ c)
  unfold c at first second w
  unfold sampleFailure tailEnvelope
  dsimp only
  unfold t at first second w
  linarith only [first,second,w,g]
