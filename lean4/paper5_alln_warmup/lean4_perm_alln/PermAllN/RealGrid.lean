module
public import PermAllN.Grid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

namespace Grid
variable {I : Type*} [Fintype I] [DecidableEq I]

def boxSet (b : I → ℕ) := Fintype.piFinset (fun i => Finset.range (b i+1))

@[simp] theorem box_mem (a b : I → ℕ) : a ∈ boxSet b ↔ a ≤ b := by
  simp [boxSet,Fintype.mem_piFinset,Pi.le_def]

def factor (b : ℕ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℝ) 1 fun j x => x / (((j:ℝ)+1)*((b:ℝ)-j))

theorem factor_succ (b j : ℕ) :
    factor b (j+1) = factor b j / (((j:ℝ)+1)*((b:ℝ)-j)) := rfl

theorem factor_pos (b j : ℕ) (h : j ≤ b) : 0 < factor b j := by
  induction j with
  | zero => simp [factor]
  | succ j ih =>
    have hl : (j:ℝ) < b := by exact_mod_cast h
    exact div_pos (ih (by omega)) (mul_pos (by positivity) (sub_pos.mpr hl))

def diag (b a : I → ℕ) : ℝ := ∏ i, factor (b i) (a i)

omit [DecidableEq I] in
theorem diag_pos {b a : I → ℕ} (h : a ≤ b) : 0 < diag b a :=
  prod_pos fun i _ => factor_pos _ _ (h i)

theorem balance (b a : I → ℕ) (i : I) (h : a i < b i) :
    diag b (inc a i) * ((inc a i i:ℝ)*((b i:ℝ)+1-inc a i i)) = diag b a := by
  have he : inc a i i = a i + 1 := by simp [inc]
  have hv : ∏ j ∈ univ.erase i, factor (b j) (inc a i j) =
      ∏ j ∈ univ.erase i, factor (b j) (a j) := by
    refine prod_congr rfl fun j hj => ?_
    simp [inc,(mem_erase.mp hj).1]
  have hl : (a i:ℝ) < b i := by exact_mod_cast h
  unfold diag
  rw [← mul_prod_erase univ _ (mem_univ i), hv, he, factor_succ, Nat.cast_add,Nat.cast_one,
    show (b i:ℝ)+1-((a i:ℝ)+1) = (b i:ℝ)-a i by ring, mul_right_comm,
    div_mul_cancel₀ _ (mul_ne_zero (by positivity) (sub_pos.mpr hl).ne'),
    mul_prod_erase univ (fun j => factor (b j) (a j)) (mem_univ i)]

/-- The real scalar product on the finite tensor of parity strings. -/
def inner (b : I → ℕ) (x y : (I → ℕ) → ℝ) :=
  ∑ a ∈ boxSet b, diag b a * (x a * y a)

theorem adjoint (b : I → ℕ) (f g : (I → ℕ) → ℝ)
    (hg : ∀ a, g a ≠ 0 → a ≤ b) :
    inner b f (up ℝ I g) = inner b (down ℝ b f) g := by
  unfold inner
  change (∑ a ∈ boxSet b, diag b a * (f a * ∑ i, g (inc a i))) =
    ∑ a ∈ boxSet b, diag b a * ((∑ i, (a i:ℝ) * ((b i:ℝ)+1-a i) * f (dec a i)) * g a)
  simp only [sum_mul,mul_sum]
  rw [sum_comm,sum_comm (s := boxSet b)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter_of_ne (p := fun a => a i < b i) (by
    intro a _ h
    have hh : inc a i i ≤ b i := hg _ (right_ne_zero_of_mul (right_ne_zero_of_mul h)) i
    simpa [inc] using hh)]
  conv_rhs =>
    rw [← sum_filter_of_ne (p := fun a => 0 < a i) (by
      intro a _ h
      by_contra! h'
      simp [Nat.eq_zero_of_le_zero h'] at h)]
  apply sum_bij (fun a _ => inc a i)
  · intro a ha
    obtain ⟨ha,hi⟩ := mem_filter.mp ha
    rw [box_mem] at ha
    rw [mem_filter,box_mem]
    refine ⟨fun j => ?_,by simp [inc]⟩
    by_cases hj : j = i
    · subst j; simpa [inc] using (show a i + 1 ≤ b i from hi)
    simpa [inc,hj] using ha j
  · intro a _ c _ h
    exact add_right_cancel h
  · intro c hc
    obtain ⟨hc,hi⟩ := mem_filter.mp hc
    rw [box_mem] at hc
    refine ⟨dec c i,mem_filter.mpr ⟨box_mem _ _ |>.mpr ?_,?_⟩,?_⟩
    · intro j
      exact le_trans (Nat.sub_le _ _) (hc j)
    · have h : c i ≤ b i := hc i
      simp [dec]; omega
    · funext j
      by_cases hj : j = i
      · subst j; simp [inc,dec]; omega
      simp [inc,dec,hj]
  · intro a ha
    have e : dec (inc a i) i = a := by funext j; simp [inc,dec]
    rw [e,← mul_assoc (diag b (inc a i)) _ _,← mul_assoc (diag b (inc a i)) _ _,
      balance b a i (mem_filter.mp ha).2,mul_assoc]

theorem inner_pos (b : I → ℕ) (g : (I → ℕ) → ℝ)
    (a : I → ℕ) (h : a ≤ b) (ha : g a ≠ 0) : 0 < inner b g g := by
  apply sum_pos'
  · intro i hi
    exact mul_nonneg (diag_pos ((box_mem i b).mp hi)).le (mul_self_nonneg _)
  · exact ⟨a,(box_mem a b).mpr h,mul_pos (diag_pos h) (mul_self_pos.mpr ha)⟩

/-- In the real model, use the positive diagonal norm of the lowering image. -/
theorem real_box : BoxRule ℝ I := by
  intro b f hf hz a ha
  let g := fun c => if wt c = wt a then f c else 0
  have hg (c) (hc : g c ≠ 0) : c ≤ b := hf c (by intro h; simp [g,h] at hc)
  have hu : up ℝ I g = 0 := by
    funext c
    change (∑ i, g (inc c i)) = 0
    by_cases h : wt c + 1 = wt a
    · simpa [g,h] using hz c
    simp [g,h]
  have he : inner b g (up ℝ I (down ℝ b g)) = (weight b a:ℝ) * inner b g g := by
    unfold inner
    rw [mul_sum]
    apply sum_congr rfl
    intro c _
    rw [(ladder b).comm, hu, map_zero, Pi.zero_apply, zero_add]
    by_cases eq : wt c = wt a
    · have hcc : weight b c = weight b a := by simp [weight,eq]
      rw [hcc]; ring
    simp [g,eq]
  rw [adjoint b _ _ (down_stable _ _ hg)] at he
  have nn : 0 ≤ inner b (down ℝ b g) (down ℝ b g) :=
    sum_nonneg fun i hi => mul_nonneg (diag_pos ((box_mem i b).mp hi)).le (mul_self_nonneg _)
  have hpos := inner_pos b g a (hf a ha) (by simpa [g] using ha)
  have hw : 0 ≤ (weight b a:ℝ) := nonneg_of_mul_nonneg_left (he ▸ nn) hpos
  have hh : 0 ≤ weight b a := by exact_mod_cast hw
  unfold weight at hh
  omega

end Grid
end PermAllN
