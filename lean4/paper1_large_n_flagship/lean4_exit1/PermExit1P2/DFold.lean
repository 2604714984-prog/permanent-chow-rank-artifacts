module

public import PermExit1P2.DTilt

@[expose] public section
noncomputable section
namespace Perm86.P2.Physical
open Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s j : ℕ} {R P : Flags n}

open Initial Real
variable [CharZero K] {b t : ℕ} {c : ℝ} {L : Parent K n} {I : P2BridgeInterface K n}
    {n2 : 2 ≤ n} {A : LocalInput I L n2} {Y : Space K n A.s} {r : History n}
    {v : Cursor K n A.s}

omit [CharZero K] in
theorem update (V : Space K n s) (f : Fin n → Bool) (i : Fin n) (z : Bool)
    (h : i ∉ r.toFinset) : Tall.path V (Function.update f i z) (i::r) =
      piece (Tall.path V f r) i z := by
  have e : Tall.path V (Function.update f i z) r = Tall.path V f r := by
    induction r with
    | nil => rfl
    | cons j u ih =>
      simp only [List.toFinset_cons,mem_insert,not_or] at h
      rw [Tall.path,Tall.path,ih h.2,Function.update_of_ne (Ne.symm h.1)]
  rw [Tall.path,e,Function.update_self]

def factor (n j t : ℕ) := 1+2*t*ratio n j

theorem accounting {k : ℕ} {x y z a : ℝ}
    (h : 2*(↑(k+1):ℝ)*ratio n j ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) :
    factor n j k*((1+ratio n j)*x + drift n d*z + drift n d*y) ≤
      factor n j (k+1)*(x+drift n d*(y+a+z)) := by
  have q : 0 ≤ ratio n j := by unfold ratio;positivity
  have p : 0 ≤ drift n d := by unfold drift;positivity
  have f : factor n j k ≤ factor n j (k+1) := by unfold factor;gcongr;omega
  have w : factor n j (k+1) ≤ 2 := by unfold factor;linarith
  have l : 0 ≤ factor n j (k+1) := by unfold factor;positivity
  have g : factor n j k*(1+ratio n j) ≤ factor n j (k+1) := by
    rw [mul_add,mul_one]
    apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (f.trans w) q) _)
    unfold factor;push_cast;exact le_of_eq (by ring)
  linarith only [mul_le_mul_of_nonneg_right g hx,
    mul_le_mul_of_nonneg_right f (mul_nonneg p hy),
    mul_le_mul_of_nonneg_right f (mul_nonneg p hz),mul_nonneg l (mul_nonneg p ha)]

set_option maxHeartbeats 800000 in
theorem foldPath (p : PrefixScale n b c) (w : prefixRoom n b c) (laws : P2SliceInterface A)
    (small : 6*(↑(b+d):ℝ) < n) (Z : Space K n (A.s+b+d))
    (hr : r ∈ orders n t) (ht : t ≤ horizon n) (h : 2*t*ratio n (b+d) ≤ 1)
    (F : Cursor K n A.s → ℝ) (hp : ∀ v, Regular A r.toFinset v → 0 ≤ F v)
    (hz : ∀ v, Regular A r.toFinset v → ∀ f, v.pieces b = Tall.path (layers A Y b) f r →
      v.level b-F v ≤ out v (b+d) (Tall.path Z f r)) :
    density (layers A Y b)-density Z ≤
      factor n (b+d) t * (answers A Y r F+drift n d*pathFee A Y b c r) := by
  induction t generalizing r F with
  | zero =>
    obtain rfl : r = [] := by simpa [orders] using hr
    have a := hz _ (initial A Y) (fun _ => false) rfl
    simp only [Cursor.level,Cursor.m,Cursor.occupation,start,out,Tall.path,card_empty,
      Nat.sub_zero] at a
    rw [factor,Nat.cast_zero,mul_zero,zero_mul,add_zero,one_mul,pathFee,mul_zero,add_zero]
    change _ ≤ F (start A Y)
    unfold density
    rw [← Nat.add_assoc] at a
    exact sub_le_comm.mp a
  | succ k ih =>
    obtain ⟨u,hu,o⟩ := mem_biUnion.mp hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp o
    have h₀ : k ≤ horizon n := by omega
    have hh : u.toFinset.card < horizon n := by rw [(ordered u hu).2.2.1];omega
    have no := mem_compl.mp hi
    have g : ∀ v, Regular A u.toFinset v → ∀ z, Regular A (i::u).toFinset (move v i z) := by
      intro v a z
      rw [List.toFinset_cons]
      exact a.next laws (by have := (a.range p hh.le).1;omega) i no z
    let G := fun v => (1+ratio n (b+d))*branch i F v + drift n d*fee L b c v i
    have pos : ∀ v, Regular A u.toFinset v → 0 ≤ G v := by
      intro v a
      have fv := hp _ (g v a true)
      have fw := hp _ (g v a false)
      have z := (a.basics p laws hh.le i).1
      have q : 0 ≤ v.fraction := by unfold Cursor.fraction;positivity
      have l : 0 ≤ 1-v.fraction := by
        have up := (a.range p hh.le).2.1
        exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast (show 0 < v.m by omega) : 0 < (v.m:ℝ))).mpr
          (by exact_mod_cast (show v.occupation ≤ v.m by omega)))
      unfold G branch mixMean drift ratio
      positivity
    have next : ∀ v, Regular A u.toFinset v → ∀ f, v.pieces b = Tall.path (layers A Y b) f u →
        v.level b-G v ≤ out v (b+d) (Tall.path Z f u) := by
      intro v a f vf
      apply one p w laws a hh i no small _ F (fun z => hp _ (g v a z))
      intro z
      rw [← update Z f i z no]
      exact hz _ (g v a z) _ (by rw [update _ _ _ _ no,← vf];rfl)
    have q : 0 ≤ ratio n (b+d) := by unfold ratio;positivity
    apply le_trans (ih hu h₀ (le_trans (by gcongr;omega) h) G pos next)
    unfold G
    rw [expectAdd,expectScale,expectScale,pathFee,← answerStep]
    exact accounting h (answerPos p laws hr ht hp) (pathPos p laws Y hu h₀)
      (answerPos p laws hu h₀ (fun v a => (a.basics p laws hh.le i).1))
      (answerPos p laws hu h₀ (fun _ _ => abs_nonneg _))

end Perm86.P2.Physical
