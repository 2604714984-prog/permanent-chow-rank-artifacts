module
public import PermPaper4Barriers.BandCut
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

open Finset Matrix MvPolynomial
noncomputable section
namespace PermPaper4Barriers.Band
@[expose] public section
variable {K A B I J D : Type} [Field K] {n : ℕ}

abbrev Param (n : ℕ) (I : Type) := Option (Fin (n-1)) × I

def frame (n : ℕ) (p : Param n I → K) (s : Sign n) (i : I) :=
  p (none,i) + ∑ j : Fin (n-1), p (some j,i) * bit K s j

def framePoly (n : ℕ) (p : Param n I → K) (i : I) : MvPolynomial (Fin (n-1)) K :=
  C (p (none,i)) + ∑ j : Fin (n-1), C (p (some j,i)) * X j

def inParam (K : Type) [Field K] (n : ℕ) (s : Sign n) (i : I) : MvPolynomial (Param n I) K :=
  X (none,i) + ∑ j : Fin (n-1), X (some j,i) * C (bit K s j)

theorem framePoly_degree (p : Param n I → K) (i : I) :
    (framePoly n p i).totalDegree ≤ 1 := by
  refine (totalDegree_add ..).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
  intro j _
  exact (totalDegree_mul ..).trans (by simp)

theorem aff_degree (q : MvPolynomial I K) (g : I → MvPolynomial D K)
    (hg : ∀ i, (g i).totalDegree ≤ 1) : (aeval g q).totalDegree ≤ q.totalDegree := by
  conv_lhs => rw [q.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial,algebraMap_eq]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add,Finsupp.prod]
  refine (totalDegree_finsetProd ..).trans (le_trans ?_ (le_totalDegree hd))
  apply sum_le_sum
  intro i _
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ (hg i)).trans (by simp))

theorem subst_eval (g : I → MvPolynomial D K) (x : D → K) (q : MvPolynomial I K) :
    eval x (aeval g q) = eval (fun i => eval x (g i)) q := by
  change aeval x (aeval g q) = aeval (fun i => aeval x (g i)) q
  rw [comp_aeval_apply]

theorem frame_low (p : Param n I → K) {d : ℕ} (q : MvPolynomial I K)
    (h : q.totalDegree ≤ d) : Low n d (fun s => eval (frame n p s) q) := by
  refine ⟨aeval (framePoly n p) q,(aff_degree q _ (framePoly_degree p)).trans h,?_⟩
  intro s
  rw [subst_eval]
  simp only [framePoly,map_add,map_sum,map_mul,eval_C,eval_X]
  rfl

def atFrame (M : Matrix B A (MvPolynomial I K)) (w : I → K) := M.map (eval w)

theorem at_mul [Fintype J] (Y : Matrix B J (MvPolynomial I K))
    (X : Matrix J A (MvPolynomial I K)) (w : I → K) :
    atFrame (Y * X) w = atFrame Y w * atFrame X w := by
  ext i j
  simp [atFrame,Matrix.mul_apply]

theorem maximum [Fintype A] (M : Matrix B A (MvPolynomial I K)) :
    ∃ w, ∀ y, (atFrame M y).rank ≤ (atFrame M w).rank := by
  let f := fun w => (atFrame M w).rank
  have hb : BddAbove (Set.range f) := by
    refine ⟨Fintype.card A,?_⟩
    rintro _ ⟨w,rfl⟩
    exact rank_le_card_width _
  obtain ⟨w,hw⟩ := Nat.sSup_mem (Set.range_nonempty f) hb
  exact ⟨w,fun y => (le_csSup hb (Set.mem_range_self y)).trans hw.symm.le⟩

variable [Infinite K]

theorem nonzero_point {p : MvPolynomial I K} (hp : p ≠ 0) : ∃ w, eval w p ≠ 0 := by
  by_contra! h
  exact hp (MvPolynomial.funext (fun w => by rw [h,map_zero]))

theorem meet {P Q : (I → K) → Prop}
    (h : ∃ p : MvPolynomial I K, p ≠ 0 ∧ ∀ w, eval w p ≠ 0 → P w)
    (g : ∃ q : MvPolynomial I K, q ≠ 0 ∧ ∀ w, eval w q ≠ 0 → Q w) :
    ∃ w, P w ∧ Q w := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := g
  obtain ⟨w,hw⟩ := nonzero_point (mul_ne_zero hp hq)
  rw [map_mul,mul_ne_zero_iff] at hw
  exact ⟨w,ep w hw.1,eq w hw.2⟩

variable [Fintype A] [Fintype B]

omit [Infinite K] in
theorem rank_open (M : Matrix B A (MvPolynomial I K)) (w : I → K) :
    ∃ p : MvPolynomial I K, p ≠ 0 ∧ ∀ y, eval y p ≠ 0 → (atFrame M w).rank ≤ (atFrame M y).rank := by
  obtain ⟨p,hp,ep⟩ := open_minor M w
  exact ⟨p,fun h => hp (by rw [h,map_zero]),ep⟩

theorem common_frame (M : Matrix B A (MvPolynomial I K)) (p : Param n I → K)
    (q : MvPolynomial I K) (hq : q ≠ 0) :
    ∃ y : Param n I → K,
      (signed n (fun s => atFrame M (frame n p s))).rank ≤
      (signed n (fun s => atFrame M (frame n y s))).rank ∧
      ∀ s, eval (frame n y s) q ≠ 0 := by
  let F : Matrix B A (MvPolynomial (Param n I) K) := ∑ s : Sign n,
    (C (chi K univ s) : MvPolynomial (Param n I) K) • M.map (aeval (inParam K n s))
  have he (y : Param n I → K) :
      signed n (fun s => atFrame M (frame n y s)) = atFrame F y := by
    ext b a
    simp only [signed,F,atFrame,Matrix.sum_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,eval_C,subst_eval,inParam,map_add,eval_X]
    rfl
  simp_rw [he]
  refine meet (rank_open F p) ?_
  refine ⟨∏ s : Sign n, aeval (inParam K n s) q,prod_ne_zero_iff.mpr ?_,?_⟩
  · intro s _ h
    obtain ⟨w,hw⟩ := nonzero_point hq
    let u : Param n I → K := fun x => if x.1 = none then w x.2 else 0
    have e := congrArg (eval u) h
    rw [subst_eval,map_zero] at e
    simp [inParam,u] at e
    exact hw e
  · intro y hy s
    rw [map_prod] at hy
    simpa only [subst_eval,inParam,map_add,map_sum,map_mul,eval_X,eval_C] using! prod_ne_zero_iff.mp hy s (mem_univ s)

end
end PermPaper4Barriers.Band
