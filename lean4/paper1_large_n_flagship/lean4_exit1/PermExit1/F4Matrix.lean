module

public import PermExit1.F4Core

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_T.T
open Finset Module LinearMap PermExit1.F4_0
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

theorem spare (n3 : 3 ≤ n) (a b : Fin n) : ∃ i, i ≠ a ∧ i ≠ b := by
  by_contra! h
  have hh : (univ : Finset (Fin n)) ⊆ {a,b} := by
    intro i _
    by_cases hi : i = a
    · simp [hi]
    · simp [h i hi]
  have : (univ : Finset (Fin n)).card ≤ 2 := (card_le_card hh).trans (by
    by_cases he : a = b <;> simp [he])
  simp at this
  omega

abbrev FrameBasis (K : Type u) [Field K] (n : ℕ) := Basis (Fin n) K (Fin n → K)

def PairSym (u w : Fin n → Fin n → K) :=
  ∀ b c, b ≠ c →
    (∀ i j, u b i * w c j + u c i * w b j = u b j * w c i + u c j * w b i) ∧
    (∀ i, u b i * w c i + u c i * w b i = 0)

def Monomial (u : Fin n → Fin n → K) :=
  ∃ π : Equiv.Perm (Fin n), ∃ r : Fin n → Kˣ, ∀ b i, u b i = if i = π b then (r b : K) else 0

theorem distinct_support (u : Fin n → Fin n → K) (hn : ∀ b, u b ≠ 0)
    (hs : ∀ b c, b ≠ c → ∀ i, u b i * u c i = 0) : Monomial u := by
  choose f hf using fun b => Function.ne_iff.mp (hn b)
  have he (b) : u b (f b) ≠ 0 := hf b
  have hi : Function.Injective f := by
    intro b c h
    by_contra ne
    exact (mul_ne_zero (he b) (show u c (f b) ≠ 0 by rw [h];exact he c)) (hs b c ne _)
  let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  refine ⟨π,fun b => Units.mk0 _ (he b),fun b i => ?_⟩
  split
  · rename_i h; subst i; rfl
  · rename_i h
    obtain ⟨c,rfl⟩ := π.surjective i
    exact (mul_eq_zero.mp (hs b c (by rintro rfl;contradiction) _)).resolve_right (he c)

theorem congruence (x y u v : Fin n → K)
    (h : ∀ i j, x i * y j + u i * v j = x j * y i + u j * v i)
    (f g : Dual K (Fin n → K)) :
    f x * g y + f u * g v = f y * g x + f v * g u := by
  have he (l : Dual K (Fin n → K)) (a) : l a = ∑ i, a i * l (Pi.single i 1) := by
    simpa using (congrArg l ((Pi.basisFun K (Fin n)).sum_repr a)).symm
  rw [he f x, he f y, he f u, he f v, he g x, he g y, he g u, he g v]
  simp only [sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  linear_combination f (Pi.single j 1) * g (Pi.single i 1) * h j i

variable [CharZero K]

theorem thirdIndex (n3 : 3 ≤ n) (u : FrameBasis K n) (w : Fin n → Fin n → K)
    (pair : PairSym u w) :
    ∃ t : K, (∀ b, w b = t • u b) ∧ (t ≠ 0 → Monomial u) := by
  have h (b c : Fin n) (bc : b ≠ c) (i j) :=
    congruence _ _ _ _ (pair b c bc).1 (u.coord i) (u.coord j)
  have off (c i : Fin n) (ci : c ≠ i) : u.repr (w c) i = 0 := by
    obtain ⟨b,bc,bi⟩ := spare n3 c i
    simpa [Basis.coord_apply,Basis.repr_self_apply,bc.symm,bi,ci] using h b c bc b i
  have diag (b c : Fin n) : u.repr (w b) b = u.repr (w c) c := by
    by_cases bc : b = c
    · rw [bc]
    simpa [Basis.coord_apply,Basis.repr_self_apply,bc,Ne.symm bc] using (h b c bc b c).symm
  let z : Fin n := ⟨0,by omega⟩
  let t := u.repr (w z) z
  have hw (b) : w b = t • u b := by
    apply u.ext_elem
    intro i
    by_cases bi : b = i
    · subst i;simpa [Basis.repr_self_apply,t] using diag b z
    · simp [off b i bi,bi]
  refine ⟨t,hw,fun ht => distinct_support _ u.ne_zero ?_⟩
  intro b c bc i
  have he := (pair b c bc).2 i
  rw [hw,hw,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at he
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : K) ≠ 0) ht)
  linear_combination he

omit [CharZero K] in
theorem test_sym (x y z w : Fin n → K) (h : symPair K x y = symPair K z w)
    (f g : Dual K (Fin n → K)) :
    f x * g y + g x * f y = f z * g w + g z * f w := by
  let B := ((LinearMap.mul K K).comp f).compl₂ g + ((LinearMap.mul K K).comp g).compl₂ f
  have he : ∀ a b, B a b = B b a := by intro a b; simp [B];ring
  exact congrArg (symLift B he) h

omit [CharZero K] in
theorem reference (n3 : 3 ≤ n) (u : FrameBasis K n) (f : Fin n → Fin n → K)
    (t t' : K) (ht : t ≠ 0)
    (pair : ∀ b c, b ≠ c → ∀ z, z = t ∨ z = t' →
      symPair K (f b + z • u b) (f c + z • u c) = symPair K (f b) (f c)) :
    (∀ b, (2 : K) • f b = (-t) • u b) ∧ t' * (t'-t) = 0 ∧ (t' = 0 ∨ t' = t) := by
  have off (b i : Fin n) (bi : b ≠ i) : u.repr (f b) i = 0 := by
    obtain ⟨c,cb,ci⟩ := spare n3 b i
    have he := test_sym _ _ _ _ (pair b c cb.symm t (.inl rfl)) (u.coord i) (u.coord c)
    simp [Basis.coord_apply,cb.symm,ci,bi] at he
    exact he.resolve_left ht
  have diag (b c : Fin n) (bc : b ≠ c) (z : K) (hz : z = t ∨ z = t') :
      z * (u.repr (f b) b + u.repr (f c) c + z) = 0 := by
    have he := test_sym _ _ _ _ (pair b c bc z hz) (u.coord b) (u.coord c)
    simp [Basis.coord_apply,bc,bc.symm] at he
    linear_combination he
  have plus (b c : Fin n) (bc : b ≠ c) :=
    (mul_eq_zero.mp (diag b c bc t (.inl rfl))).resolve_left ht
  have he (b) : (2 : K) • f b = (-t) • u b := by
    apply u.ext_elem
    intro i
    by_cases bi : b = i
    · subst i
      obtain ⟨c,cb,_⟩ := spare n3 b b
      obtain ⟨a,ab,ac⟩ := spare n3 b c
      simp
      linear_combination plus a b ab + plus c b cb - plus a c ac
    · simp [off b i bi,bi]
  let b : Fin n := ⟨0,by omega⟩
  obtain ⟨c,cb,_⟩ := spare n3 b b
  have hz : t' * (t'-t) = 0 := by
    linear_combination diag c b cb t' (.inr rfl) - t' * plus c b cb
  exact ⟨he,hz,by simpa [sub_eq_zero] using hz⟩

end PermExit1.F4_T.T
