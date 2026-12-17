module
public import PermPaper4Barriers.CurveQuotient

noncomputable section
open MvPolynomial Finset Module
open scoped Classical Polynomial RatFunc
namespace PermPaper4Barriers.Completion
open Curve CurveA
@[expose] public section

variable {K : Type} [Field K] {n : ℕ}
abbrev PS (n : ℕ) (K : Type) [Field K] := MvPolynomial (Smith.Cell n) (PowerSeries K)
abbrev LS (n : ℕ) (K : Type) [Field K] := MvPolynomial (Smith.Cell n) (LaurentSeries K)

def fraction (f : PS n K) : LS n K :=
  MvPolynomial.map (algebraMap (PowerSeries K) (LaurentSeries K)) f

def reduce (f : PS n K) : Form n K := MvPolynomial.map PowerSeries.constantCoeff f

def complete (f : MvPolynomial (Smith.Cell n) K[X]) : PS n K :=
  MvPolynomial.map Polynomial.coeToPowerSeries.ringHom f

theorem fraction_complete (f : MvPolynomial (Smith.Cell n) K[X]) :
    fraction (complete f) = laurent K (generic f) := by
  rw [fraction,complete,MvPolynomial.map_map,laurent,generic,MvPolynomial.map_map]
  have he : (algebraMap (PowerSeries K) (LaurentSeries K)).comp
      Polynomial.coeToPowerSeries.ringHom =
      (algebraMap (RatFunc K) (LaurentSeries K)).comp (algebraMap K[X] (RatFunc K)) := by
    exact RingHom.ext (fun a => RatFunc.coe_coe a)
  rw [he]

theorem reduce_complete (f : MvPolynomial (Smith.Cell n) K[X]) :
    reduce (complete f) = residue f := by
  rw [reduce,complete,MvPolynomial.map_map,residue]
  have he : (PowerSeries.constantCoeff (R := K)).comp Polynomial.coeToPowerSeries.ringHom =
      Polynomial.evalRingHom (0 : K) := by
    apply RingHom.ext
    intro a
    change PowerSeries.constantCoeff (a : PowerSeries K) = Polynomial.eval 0 a
    rw [Polynomial.constantCoeff_coe,Polynomial.coeff_zero_eq_eval_zero]
  rw [he]

/-- Every integral dependence reduces to zero coefficients modulo X. Repeat after dividing by X. -/
theorem reduce_independent {d : ℕ} (f : Fin d → PS n K)
    (h : LinearIndependent K (fun i => reduce (f i))) :
    LinearIndependent (PowerSeries K) f := by
  rw [Fintype.linearIndependent_iff]
  rw [Fintype.linearIndependent_iff] at h
  have hs (a : Fin d → PowerSeries K) (ha : ∑ i, a i • f i = 0) (i : Fin d) :
      PowerSeries.constantCoeff (a i) = 0 := by
    apply h (fun j => PowerSeries.constantCoeff (a j)) _ i
    simpa only [reduce,map_sum,smul_eq_C_mul,map_mul,map_C,map_zero] using congrArg reduce ha
  intro a ha i
  apply PowerSeries.ext
  intro r
  rw [map_zero]
  induction r generalizing a with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hs a ha i
  | succ r ih =>
    choose b hb using fun j => PowerSeries.X_dvd_iff.mpr (hs a ha j)
    have he : ∑ j, b j • f j = 0 := by
      have ht : (PowerSeries.X : PowerSeries K) • (∑ j, b j • f j) = 0 := by
        rw [Finset.smul_sum]
        simp only [smul_smul,← hb,ha]
      exact (smul_eq_zero.mp ht).resolve_left PowerSeries.X_ne_zero
    rw [hb,PowerSeries.coeff_succ_X_mul,ih b he]

theorem generic_independent_of_reduce {d : ℕ} (f : Fin d → PS n K)
    (h : LinearIndependent K (fun i => reduce (f i))) :
    LinearIndependent (LaurentSeries K) (fun i => fraction (f i)) := by
  apply transport_independent fraction _ _ _ _ (reduce_independent f h)
  · exact MvPolynomial.map_injective _ (IsFractionRing.injective _ _)
  · exact map_zero _
  · exact fun _ g => map_sum _ g univ
  · intro a p
    simp [fraction,smul_eq_C_mul]

def extension (V : Submodule (RatFunc K) (Form n (RatFunc K))) :=
  Submodule.span (LaurentSeries K) (Set.range (fun f : V => laurent K f.val))

def specialSeries (U : Submodule (LaurentSeries K) (LS n K)) :=
  Submodule.span K {p | ∃ f : PS n K, fraction f ∈ U ∧ p = reduce f}

theorem extend_mem {U : Submodule (LaurentSeries K) (LS n K)}
    {V : Submodule (RatFunc K) (Form n (RatFunc K))}
    {s : Set (Form n (RatFunc K))} (h : V = Submodule.span (RatFunc K) s)
    (hs : ∀ p ∈ s, laurent K p ∈ U) : extension V ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  have hx : p.val ∈ Submodule.span (RatFunc K) s := h.le p.property
  change laurent K p.val ∈ U
  generalize p.val = x at hx ⊢
  induction hx using Submodule.span_induction with
  | mem f hf => exact hs f hf
  | zero => simp [laurent]
  | add a b _ _ ha hb => unfold laurent; rw [map_add]; exact U.add_mem ha hb
  | smul c f _ hf =>
    have HE : laurent K (c • f) = algebraMap (RatFunc K) (LaurentSeries K) c • laurent K f := by
      unfold laurent
      rw [smul_eq_C_mul,map_mul,map_C,smul_eq_C_mul]
    rw [HE]
    exact U.smul_mem _ hf

theorem extended (V : Submodule (RatFunc K) (Form n (RatFunc K))) {j : ℕ}
    (h : V ≤ homogeneousSubmodule (Smith.Cell n) (RatFunc K) j)
    (hg : V = Submodule.span (RatFunc K) (Set.range (fun f : lattice V => generic f.val))) :
    specialSeries (extension V) = special V := by
  have := finite_lattice V h
  obtain ⟨m,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := K[X]) (M := lattice V)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    rw [special_basis V b]
    by_contra he
    let y := fun i => complete (b i).val
    let u : Fin (m+1) → PS n K := Fin.cons f y
    have hr : (fun i => reduce (u i)) = Fin.cons (reduce f) (fun i => residue (b i).val) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp [u,y,reduce_complete]
    have hs : (fun i => fraction (u i)) = Fin.cons (fraction f)
        (fun i => laurent K (generic (b i).val)) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp [u,y,fraction_complete]
    have hi := generic_independent_of_reduce u (by rw [hr]; exact (special_independent V b).finCons he)
    rw [hs,linearIndependent_finCons] at hi
    apply hi.2
    apply extend_mem (hg.trans (generic_basis V b)) _ hf
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  apply Submodule.subset_span
  refine ⟨complete p.val,?_,(reduce_complete p.val).symm⟩
  rw [fraction_complete]
  exact Submodule.subset_span ⟨⟨generic p.val,p.property⟩,rfl⟩

theorem extension_sum {ι : Sort*} (V : ι → Submodule (RatFunc K) (Form n (RatFunc K))) :
    extension (⨆ i, V i) = ⨆ i, extension (V i) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨p,hp⟩,rfl⟩
    change laurent K p ∈ _
    refine Submodule.iSup_induction V (motive := fun p => laurent K p ∈ ⨆ i, extension (V i)) hp ?_ ?_ ?_
    · intro i x hx
      exact Submodule.mem_iSup_of_mem i (Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩)
    · simp [laurent]
    · intro a b ha hb
      unfold laurent
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  refine iSup_le fun i => Submodule.span_mono ?_
  rintro _ ⟨p,rfl⟩
  exact ⟨⟨p.val,Submodule.mem_iSup_of_mem i p.property⟩,rfl⟩

theorem read_partials (p : Form n (RatFunc K)) (xs : List (Smith.Cell n)) :
    laurent K (Smith.partials p xs) = Smith.partials (laurent K p) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [Smith.partials_cons,Smith.partials_cons,← ih,laurent,laurent,pderiv_map]

theorem extension_derivatives (p : Form n (RatFunc K)) (j : ℕ) :
    extension (derivatives j p) = derivatives j (laurent K p) := by
  apply le_antisymm
  · apply extend_mem (V := derivatives j p) (s := {f | ∃ xs : List (Smith.Cell n),
      xs.length = n-j ∧ f = Smith.partials p xs}) rfl
    rintro _ ⟨xs,hx,rfl⟩
    rw [read_partials]
    exact Submodule.subset_span ⟨xs,hx,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨xs,hx,rfl⟩
  rw [← read_partials]
  exact Submodule.subset_span ⟨⟨_,Submodule.subset_span ⟨xs,hx,rfl⟩⟩,rfl⟩

variable (K)

theorem curveA_complete (hn : 1 ≤ n) {j : ℕ} (hj : j ≤ n) (S : Finset (Signs n)) :
    specialSeries (⨆ s ∈ S, derivatives j (laurent K (generic (curveAParent K n s)))) =
      limit K j S := by
  have he := congrArg extension (batch_eq K hn hj S)
  simp only [extension_sum,extension_derivatives] at he
  rw [he]
  apply extended _ (CurveA.homogeneous K j S)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨J,s⟩,rfl⟩
    apply Submodule.subset_span
    exact ⟨⟨∏ c ∈ J.val, curveASlot K n s.val c,Submodule.subset_span ⟨(J,s),rfl⟩⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact f.property

theorem curveB_complete (hn : 1 ≤ n) {j : ℕ} (hj : j ≤ n) :
    specialSeries (⨆ a : Masks n, derivatives j
      (laurent K (generic (curveBParent K n ((masks n).symm a))))) = special (layer K n j) := by
  have he := congrArg extension (batch_eq_B K hn hj)
  simp only [extension_sum,extension_derivatives] at he
  rw [he]
  exact extended _ (layer_homogeneous K n j) (layer_lifts K n j)

def projectedRank (S : Finset (Signs n)) :=
  finrank K ((specialSeries (⨆ s ∈ S, derivatives 3
    (laurent K (generic (curveAParent K n s))))).map (target K n).mkQ)

theorem projectedRank_eq (hn : 4 ≤ n) (S : Finset (Signs n)) :
    projectedRank K S = kflat K S := by
  rw [projectedRank,curveA_complete K (by omega) (by omega),kflat,projected,to_limit K hn]

theorem curveA_failure [CharZero K] (hn : 4 ≤ n) :
    let S := mid n 3
    let T := mid n 7
    projectedRank K S + projectedRank K T <
      projectedRank K (S ∪ T) + projectedRank K (S ∩ T) ∧
    projectedRank K (small n) = 3*n.choose 3 ∧
    projectedRank K T = 3*n.choose 3 ∧
    projectedRank K S = 3*n.choose 3 ∧
    projectedRank K (full n) = 4*n.choose 3 := by
  dsimp only
  simp only [projectedRank_eq K hn]
  refine ⟨non_submodular K hn,small_rank K hn,?_,?_,full_rank K hn⟩
  · rw [kflat,middle_eq K hn (Or.inr rfl)]
    exact small_rank K hn
  · rw [kflat,middle_eq K hn (Or.inl rfl)]
    exact small_rank K hn

theorem parent_B [CharZero K] (hn : 4 ≤ n) (a : Masks n) :
    finrank (LaurentSeries K) (derivatives (halfR n)
      (laurent K (generic (curveBParent K n ((masks n).symm a))))) = centralD n := by
  let f := fun c i => algebraMap (RatFunc K) (LaurentSeries K) (coeffB K a c i)
  have h : laurent K (generic (curveBParent K n ((masks n).symm a))) =
      ∏ c, lin f c := by
    rw [generic, ← parent K a,subproduct,laurent,map_prod]
    apply prod_congr rfl
    intro c _
    rw [slot_formula]
    simp [lin,f]
  have he (c : Fin n) : f c ⟨0,by omega⟩ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc K) (LaurentSeries K)).injective).mpr
      (row_zero_nonzero K a c (by omega))
  rw [h,derivative_rank _ _ he (by unfold halfR; omega)]
  rfl

def W (n j : ℕ) (a : Masks n) :=
  derivatives j (laurent K (generic (curveBParent K n ((masks n).symm a))))

def defect (n : ℕ) : ℤ :=
  (∑ a : Masks n, (finrank (LaurentSeries K) (W K n (halfR n) a) : ℤ)) + (centralD n : ℤ)^2 -
    finrank K (specialSeries (⨆ a, W K n (halfR n) a)) -
    finrank K (specialSeries (⨆ a, W K n (halfH n) a))

theorem curveB_failure [CharZero K] (hn : 4 ≤ n) :
    (∀ j, j = halfR n ∨ j = halfH n →
      finrank K (specialSeries (⨆ a, W K n j a)) = glynnG n * centralD n) ∧
    defect K n = centralFlatSlack n ∧ defect K n < 0 := by
  have h : ∀ j, j = halfR n ∨ j = halfH n →
      finrank K (specialSeries (⨆ a, W K n j a)) = glynnG n * centralD n := by
    intro j hj
    unfold W
    rw [curveB_complete K (by omega) (by unfold halfR halfH at *; omega)]
    exact flat_rank K hn hj
  have he : defect K n = centralFlatSlack n := by
    rw [defect,h _ (Or.inl rfl),h _ (Or.inr rfl)]
    have hp (a : Masks n) : finrank (LaurentSeries K) (W K n (halfR n) a) = centralD n :=
      parent_B K hn a
    simp only [hp,sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
    unfold Masks
    rw [Fintype.card_fin]
    unfold centralFlatSlack
    ring
  exact ⟨h,he,he.trans_lt (centralFlatSlack_neg hn)⟩

end
end PermPaper4Barriers.Completion
