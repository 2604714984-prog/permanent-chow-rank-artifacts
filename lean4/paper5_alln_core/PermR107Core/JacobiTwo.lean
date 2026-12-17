module
public import PermR107Core.JacobiLaws

@[expose] public section
noncomputable section
namespace PermR107Core.Jacobi
variable {a v h κ R u l m : ℝ}

def twoP (l m : ℝ) := ![l/(l-m), -m/(l-m)]
def twoX (l m : ℝ) := ![m,l]
def twoValue (a v h : ℝ) :=
  value a (twoP (L v h) (h-L v h)) (twoX (L v h) (h-L v h))

theorem two_exact (hl : 0 < l) (hm : m < 0) (hs : l+m = h)
    (hp : l*m = -v) (hd : delta v R h = 0) :
    ExactLaw v h R (twoP l m) (twoX l m) := by
  have hml := hm.trans hl
  have hden := sub_pos.mpr hml
  have hm0 : l/(l-m) + -m/(l-m) = 1 := by field_simp; ring
  have hm1 : l/(l-m)*m + -m/(l-m)*l = 0 := by field_simp; ring
  have hm2 : l/(l-m)*m^2 + -m/(l-m)*l^2 = v := by
    linear_combination -l*m*hm0 + (l+m)*hm1 - hp
  have hm3 : l/(l-m)*m^3 + -m/(l-m)*l^3 = h*v := by
    linear_combination -l*m*hm1 + (l+m)*hm2 + v*hs
  have hm4 : l/(l-m)*m^4 + -m/(l-m)*l^4 - v^2 = R := by
    unfold delta at hd
    linear_combination -l*m*hm2 + (l+m)*hm3 + h*v*hs - v*hp - hd
  constructor
  · intro i
    fin_cases i
    · exact div_pos hl hden
    exact div_pos (neg_pos.mpr hm) hden
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [twoX, hml.ne, hml.ne']
  · rw [Fin.sum_univ_two]; exact hm0
  · rw [Fin.sum_univ_two]; exact hm1
  · rw [Fin.sum_univ_two]; exact hm2
  · rw [Fin.sum_univ_two]; exact hm3
  · rw [Fin.sum_univ_two]; exact hm4

theorem boundary_atoms (hv : 0 < v) (hd : delta v R h = 0) :
    ExactLaw v h R (twoP (L v h) (h-L v h)) (twoX (L v h) (h-L v h)) := by
  have he := F_L hv h
  unfold F at he
  exact two_exact (L_pos hv h) (by linarith [L_sub_pos hv h]) (by ring) (by linarith) hd

theorem negative_endpoint (hv : 0 < v) (hr : 0 ≤ R) :
    delta v R (-√(R/v)) = 0 := by
  unfold delta
  rw [neg_sq, Real.sq_sqrt (div_nonneg hr hv.le), div_mul_cancel₀ _ hv.ne', sub_self]

/-- Exact feasibility, including the boundary case of nonpositive skew. -/
theorem feasible_iff (hv : 0 < v) (hr : 0 ≤ R) :
    (∃ n : ℕ, ∃ p x : Fin n → ℝ, Feasible v κ R p x) ↔ -√(R/v) ≤ κ := by
  constructor
  · rintro ⟨_,_,_,H⟩
    exact H.lower_skew hv
  intro hk
  exact ⟨2, _, _, (boundary_atoms hv (negative_endpoint hv hr)).feasible hv hk⟩

theorem fair_atoms (hv : 0 < v) : ExactLaw v 0 0 ![(1:ℝ)/2,1/2] ![-√v,√v] := by
  have h := boundary_atoms (R := 0) (h := 0) hv (by simp [delta])
  rw [L_zero hv, zero_sub] at h
  have he : twoP (√v) (-√v) = ![1/2,1/2] := by
    have hs := Real.sqrt_pos.mpr hv
    funext i
    fin_cases i <;> simp [twoP] <;> field_simp <;> ring
  rw [he] at h
  exact h

variable {ι : Type*} [Fintype ι] {p x : ι → ℝ}

theorem boundary_support (H : Feasible v κ R p x)
    (hd : delta v R h = 0) (hh : h ≤ 0)
    (hk : h = min κ (√(R/v))) (i : ι) (hi : 0 < p i) : F v h (x i) = 0 := by
  have h3 : h^2*v ≤ h * (∑ j, p j * x j ^ 3) := by
    rcases min_choice κ (√(R/v)) with h'|h'
    · rw [hk, h', pow_two, mul_assoc]
      exact mul_le_mul_of_nonpos_left H.third (by linarith)
    have h0 : h = 0 := by linarith [Real.sqrt_nonneg (R/v)]
    simp [h0]
  have hle : ∑ j, p j * (F v h (x j))^2 ≤ 0 := by
    rw [H.residual]
    unfold delta at hd
    linarith only [h3, hd, H.fourth]
  have hsingle := Finset.single_le_sum (f := fun j => p j * F v h (x j)^2)
    (fun j _ => mul_nonneg (H.pos j) (sq_nonneg _)) (Finset.mem_univ i)
  by_contra hn
  exact (not_lt.mpr (hsingle.trans hle)) (mul_pos hi (sq_pos_of_ne_zero hn))

/-- Equality of all test integrals certifies uniqueness, even with repeated nodes. -/
theorem boundary_unique (hv : 0 < v) (H : Feasible v κ R p x)
    (hd : delta v R h = 0) (hh : h ≤ 0)
    (hk : h = min κ (√(R/v))) (f : ℝ → ℝ) :
    ∑ i, p i * f (x i) =
      ∑ i, twoP (L v h) (h-L v h) i * f (twoX (L v h) (h-L v h) i) := by
  let l := L v h
  let m := h-l
  have hml : m < l := by unfold m l; linarith [L_pos hv h]
  have hden := sub_pos.mpr hml
  have point (i : ι) : p i * f (x i) =
      p i * ((l*f m - m*f l)/(l-m)) + (p i*x i) * ((f l-f m)/(l-m)) := by
    rcases (H.pos i).eq_or_lt with h0|hi
    · simp [← h0]
    have he := boundary_support H hd hh hk i hi
    rw [F_factor hv] at he
    have he' : x i = l ∨ x i = m := by
      unfold m l
      rcases mul_eq_zero.mp he with ht|ht
      · exact Or.inl (sub_eq_zero.mp ht)
      exact Or.inr (by linarith)
    rcases he' with he'|he' <;> rw [he'] <;> field_simp <;> ring
  simp_rw [point, Finset.sum_add_distrib, ← Finset.sum_mul, H.mass, H.mean]
  rw [Fin.sum_univ_two]
  change _ = l/(l-m)*f m + -m/(l-m)*f l
  field_simp
  ring

theorem boundary_nonpositive (hv : 0 < v) (hd : delta v R h = 0)
    (hh : h ≤ 0) (hk : h = min κ (√(R/v))) :
    Sharp a v κ R (twoValue a v h) h 2 := by
  refine ⟨?_, hk.le.trans (min_le_left _ _), _, _, boundary_atoms hv hd, rfl, Or.inl ⟨hd,hh,hk⟩⟩
  intro ι inst p x H
  exact (boundary_unique hv H hd hh hk (fun z => max (z-a) 0 ^ 2)).le

def boundarySlope (a v l : ℝ) := (l^2 - 2*a*l + v^2/l^2) / (2*(a+v/l))

theorem boundary_positive (ha : 0 < a) (hv : 0 < v) (hd : delta v R h = 0)
    (hk : h = min κ (√(R/v))) (hal : a < L v h)
    (hgood : 0 ≤ (L v h)^2 - 2*a*L v h + v^2/(L v h)^2) :
    Sharp a v κ R (twoValue a v h) h 2 := by
  let l := L v h
  let m := h-l
  let b := boundarySlope a v l
  let c := a*(2*(l+b))-l^2
  have hl : 0 < l := L_pos hv h
  have hm : m < 0 := by unfold m l; linarith [L_sub_pos hv h]
  have he : l^2 - h*l - v = 0 := F_L hv h
  have hm' : m = -(v/l) := by unfold m; field_simp; linarith
  have hb : 0 ≤ b := div_nonneg hgood (by positivity)
  have hmz : m^2 + 2*b*m - c = 0 := by
    rw [hm']
    unfold c b boundarySlope
    field_simp
    ring
  have H := boundary_atoms hv hd
  have hD : 0 < 2*(l+b) := by positivity
  have hc : c = a*(2*(l+b))-l^2 := rfl
  have hsat : ∀ i, ((twoX l m i)^2 + 2*b*twoX l m i - c)^2 =
      max (twoX l m i - a) 0 ^ 2 * (2*(l+b))^2 := by
    intro i
    fin_cases i
    · exact lower_contact (hm.trans ha) hmz
    exact upper_contact hal hc
  refine ⟨?_, hk.le.trans (min_le_left _ _), _, _, H, rfl,
    Or.inr ⟨l,b,c,hb,hD,hc,Or.inr hk,hsat⟩⟩
  intro ι inst q y H'
  refine exact_tangent_optimum H H' hb hD hc ?_ hsat
  right
  rcases min_choice κ (√(R/v)) with h'|h'
  · rw [hk,h']; exact H'.third
  rw [hk,h']; exact H'.upper_skew hv

end PermR107Core.Jacobi
