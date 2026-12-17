module
public import PermExit4.Position

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4

open Polynomial
variable {K Z : Type*} [Field K] [CommRing Z] [Module K Z] {f : Z → K} {d n m : ℕ}

theorem line_degree (h : f ∈ polynomials K Z d) (v : Z) :
    ∃ p : Polynomial K, p.natDegree ≤ d ∧ ∀ t, f (t • v) = p.eval t := by
  induction d generalizing f with
  | zero => exact ⟨C (f 0),by simp,fun t => by rw [eval_C,poly_zero h _ 0]⟩
  | succ d ih =>
    rw [polynomials] at h
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨l,c,g,hg,rfl⟩ := h
      obtain ⟨p,hp,he⟩ := ih hg
      refine ⟨(X*C (l v)+C c)*p, natDegree_mul_le.trans ?_,fun t => by simp [he]; exact Or.inl (mul_comm _ _)⟩
      have h1 : (X*C (l v)+C c).natDegree ≤ 1 :=
        natDegree_add_le_of_degree_le (natDegree_mul_le.trans (by simp)) (by simp)
      omega
    | zero => exact ⟨0,by simp,by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨p,hp,he⟩ := a
      obtain ⟨q,hq,he'⟩ := b
      exact ⟨p+q,natDegree_add_le_of_degree_le hp hq,by simp [he,he']⟩
    | smul r _ _ a =>
      obtain ⟨p,hp,he⟩ := a
      exact ⟨C r*p,natDegree_mul_le.trans (by simpa),by simp [he]⟩

theorem exact_on_line [CharZero K] (v : Z)
    (he : ∀ t : K, f (t • v) = 1 - (1+t)^(d+1)) : f ∉ polynomials K Z d := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  intro h
  obtain ⟨p,hp,hv⟩ := line_degree h v
  have e : p = 1 - (X+C 1)^(d+1) := Polynomial.funext fun t => by
    rw [← hv,he]; simp [add_comm]
  have hn : ((X+C 1 : Polynomial K)^(d+1)).natDegree = d+1 := by
    rw [natDegree_pow,natDegree_X_add_C,mul_one]
  rw [e,natDegree_sub_eq_right_of_natDegree_lt (by rw [hn];simp),hn] at hp
  omega

theorem exact_minor [CharZero K] {F : Coeff K n} {c : K}
    (hs : supported F c) (hm : m+1 ≤ n) :
    ∃ Q ∈ polynomials K (Coeff K n) (m+1), Q ∉ polynomials K _ m ∧ Q 0 = 0 ∧
      ∀ x : Fin m → Torus K n, ∀ l : Fin m → K,
        Q (∑ i, scaleWord F (x i) (l i) - target K n) = 1 := by
  obtain ⟨Q,hQ,hz,he,hl⟩ := minor_certificate hs hm
  exact ⟨Q,hQ,exact_on_line _ hl,hz,he⟩

theorem exact_sharp [CharZero K] (S : Finset (Fin m)) (hn : n = m-S.card+1) :
    ∃ Q : (Fin m → PairVec K n) → Square K n → K, Reads S Q ∧
      ∀ p, (Matrix.of (rest S p)).det ≠ 0 →
        Q p ∈ polynomials K _ n ∧ Q p ∉ polynomials K _ (m-S.card) ∧
        Q p 0 = 0 ∧ Q p (residual outer (eye K n) p) = 1 := by
  subst n
  obtain ⟨Q,hr,h⟩ := sharp_budget (K := K) S rfl
  refine ⟨Q,hr,fun p hp => ?_⟩
  obtain ⟨ha,hb,hc,he⟩ := h p hp
  exact ⟨ha,exact_on_line _ he,hb,hc⟩

end PermExit4

