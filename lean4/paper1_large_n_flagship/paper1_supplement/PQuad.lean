import PermExit1P2.GQuad
import PermExit1P2.QuadInterior
import PermExit1P2.DOutSite
import PermExit1P2.DPhysical

/-! Lemma 19 with arbitrary real width rate. The rank restriction, finite
separation and greedy argument are those of QuadFit, QuadHeavy, QuadMiddle,
QuadDot and QuadInterior with the fixed sampling plan removed. -/
noncomputable section
namespace Perm86.P2.Quad.VariableRate
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {U : Flags n} {ξ : Fin n → ℝ} {J : Space K n 2} {I : Finset (Edge n)}

structure Rate where
  c : ℝ
  pos : 0 < c
  c₃ : ℝ
  cut : ℝ
  γ : ℝ
  interior : c₃ = c^2/16 ∧ 8/c₃ < cut ∧
    0 < γ ∧ γ < min (c₃/32) (c^2/(256*(16*cut)^2))

def chooseRate (c : ℝ) (hc : 0 < c) : Rate :=
  let a := c^2/16
  let d := 8/a+1
  let g := min (a/32) (c^2/(256*(16*d)^2))
  { c := c, pos := hc, c₃ := a, cut := d, γ := g/2
    interior := by
      have ga : 0 < a := by unfold a; positivity
      have gd : 0 < d := by unfold d; positivity
      have gg : 0 < g := by unfold g; positivity
      exact ⟨rfl, lt_add_one _,half_pos gg, half_lt_self gg⟩ }

variable {e : Rate}

theorem cThreePos (e : Rate) : 0 < e.c₃ := by
  rw [e.interior.1]
  have := e.pos
  positivity

theorem cutPositive (e : Rate) : 0 < e.cut := by
  have h := cThreePos e
  exact lt_trans (by positivity) e.interior.2.1

def ranks (J : Space K n 2) (U : Flags n) (e : Rate) :=
  (∀ S ⊆ U, e.c₃*n*S.card/2 ≤ rank J (meets U S)) ∧
  (∀ S ⊆ U, U.card/(16*e.cut) ≤ (S.card:ℝ) →
    e.c^2*S.card^2/8 ≤ rank J (inside S))

theorem nestedDensity (e : Rate) {J : Space K n 2} (law : Nested L J)
    (hw : ∀ S, e.c*S.card ≤ dim (slotSpan L S)) {S U : Flags n} (h : S ⊆ U) :
    e.c^2*S.card*U.card/4-S.card ≤ rank J (meets U S) := by
  have p : 0 < e.c := by exact e.pos
  have g := mul_le_mul (hw S) (hw U) (by positivity) (by unfold dim;positivity)
  linarith only [g,law S U h]

theorem internalEnough {T N : ℕ} (a : 8*(1+(T:ℝ))*(32*e.cut)^2 ≤ e.c^2*n)
    (hN : n ≤ 2*N) (hu : N ≤ n)
    (z : ℝ) (hz : z ∈ Set.Icc (N/(16*e.cut)) N) :
    e.c^2*z^2/4-z-T*(n:ℝ) ≥ e.c^2*z^2/8 := by
  have b : (N:ℝ) ≤ n := by exact_mod_cast hu
  have y : (n:ℝ) ≤ 2*N := by exact_mod_cast hN
  have c := cutPositive e
  have l : (n:ℝ) ≤ z*(32*e.cut) := by
    linarith [(div_le_iff₀ (by positivity : 0 < 16*e.cut)).mp hz.1]
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) l 2) (sq_nonneg e.c)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (32*e.cut)^2)
  linarith only [g,mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right (hz.2.trans b) (sq_nonneg (32*e.cut))]

theorem retainedRanks (e : Rate) (law : Nested L J)
    (hw : ∀ S, e.c*S.card ≤ dim (slotSpan L S)) (R : Flags n) (hn : 2 ≤ n)
    (ht : 2*(1+2/e.c₃)*R.card ≤ (n:ℝ)) (hm : 16 ≤ e.c^2*n)
    (hi : 8*(1+(R.card:ℝ))*(32*e.cut)^2 ≤ e.c^2*n) :
    ∃ H ⊆ Rᶜ, e.c₃*H.card ≤ 2*R.card ∧ n ≤ 2*(Rᶜ \ H).card ∧
      ranks (retain (clean J R) (Rᶜ \ H)) (Rᶜ \ H) e := by
  let V := clean J R
  let d := e.c₃
  have dp : 0 < d := cThreePos _
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have limit : 2*(R.card:ℝ) ≤ n := by
    change 2*(1+2/d)*R.card ≤ (n:ℝ) at ht
    linarith only [ht,show (0:ℝ) ≤ 2/d*R.card by positivity]
  have rt : 2*R.card ≤ n := by exact_mod_cast limit
  have l : (n:ℝ) ≤ 2*Rᶜ.card := by
    exact_mod_cast (show n ≤ 2*Rᶜ.card by rw [card_compl,Fintype.card_fin];omega)
  have h₀ : rank V (meets Rᶜ ∅) = 0 := by
    have hz : meets Rᶜ (∅ : Flags n) = ∅ := by ext; simp [meets]
    rw [hz]
    simp [rank,dim]
  have h₁ : ∀ S ⊆ Rᶜ, d*n*S.card-R.card*(n:ℝ) ≤ rank V (meets Rᶜ S) := by
    intro S hs
    have g := nestedDensity e law hw hs
    have u := (rankRestrict (show V ≤ J from inf_le_left) (meets Rᶜ S)).trans
      (add_le_add le_rfl (cleanLoss J R))
    have a := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ e.c^2*S.card)
    have y : e.c^2*n*S.card/8-S.card ≥ d*n*S.card := by
      rw [show d = e.c^2/16 from e.interior.1]
      linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) S.card)]
    linarith only [g,a,u,y]
  obtain ⟨H,hH,hcount,hg⟩ := exceptionChoice Rᶜ (fun S => rank V (meets Rᶜ S))
    (fun H S => rank (retain V (Rᶜ \ H)) (meets (Rᶜ \ H) S)) h₀ h₁
    (fun H _ S _ _ => projectionCost V Rᶜ H S)
  have count : d*H.card ≤ 2*R.card := by
    apply le_of_mul_le_mul_right _ pn
    linarith only [hcount]
  let U := Rᶜ \ H
  have b : n ≤ 2*U.card := by
    have z : (H.card:ℝ) ≤ 2/d*R.card := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ dp).mpr (by linarith only [count])
    have g : 2*(R.card + H.card : ℝ) ≤ n := by linarith only [z,ht]
    have u : 2*(R.card+H.card) ≤ n := by exact_mod_cast g
    unfold U
    rw [card_sdiff_of_subset hH,card_compl,Fintype.card_fin]
    omega
  have high : U.card ≤ n := by simpa using card_le_univ U
  refine ⟨H,hH,count,b,?_,?_⟩
  · intro S hs
    exact hg S (hs.trans sdiff_subset) (disjoint_of_subset_right hs disjoint_sdiff_self_right)
  · intro S hs ha
    have sub : inside S ⊆ inside U := fun A h =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans hs⟩
    have p := (rankMono J (show meets S S ⊆ inside S from filter_subset _ _)).trans
      (cleanRank J R U sub)
    have m := internalEnough hi b high S.card ⟨ha,by exact_mod_cast card_le_card hs⟩
    change _ ≤ rank (retain (clean J R) U) (inside S)
    linarith only [m,p,nestedDensity e law hw (Subset.refl S)]

theorem tinyPartners (e : Rate) (s : 0 ≤ ∑ i ∈ U, ξ i) (z : ∑ i ∈ U, max (ξ i) 0 = (U.card:ℝ)) :
    ((low U ξ e.cut).card:ℝ) ≤ e.c₃*U.card/8 := by
  let D := e.cut
  have h : ∑ i ∈ U, (if ξ i < -D then D else 0) ≤ ∑ i ∈ U, (max (ξ i) 0-ξ i) := by
    apply sum_le_sum
    intro i _
    split <;> linarith [le_max_right (ξ i) 0,le_max_left (ξ i) 0]
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_sub_distrib,z] at h
  have a := mul_le_mul_of_nonneg_right e.interior.2.1.le
    (Nat.cast_nonneg (α:=ℝ) (low U ξ D).card)
  have d := cThreePos e
  have b : 8*(low U ξ D).card ≤ e.c₃*(D*(low U ξ D).card) := by
    rw [div_mul_eq_mul_div] at a
    linarith only [(div_le_iff₀ d).mp a]
  change (↑(low U ξ D).card:ℝ)*D ≤ _ at h
  linarith only [b,mul_le_mul_of_nonneg_left (show (↑(low U ξ D).card:ℝ)*D ≤ U.card by linarith) d.le]

theorem heavyCounts (v : ranks J U e) (g : greedy J U ξ I)
    (s : 0 ≤ ∑ i ∈ U, ξ i) (z : ∑ i ∈ U, max (ξ i) 0 = (U.card:ℝ))
    (t : ℝ) (ht : 0 ≤ t) :
    e.c₃*U.card/4*((heavy U ξ e.cut).filter fun i => t ≤ ξ i/2).card ≤
    ((I.filter fun A => t < weight ξ A).card:ℝ) := by
  let D := e.cut
  let S := (heavy U ξ D).filter fun i => t ≤ ξ i/2
  let B := low U ξ D
  let P := (inside U).filter fun A => t < weight ξ A
  let F := (meets U S).filter fun A => ¬ t < weight ξ A
  have hu : S ⊆ U := (filter_subset _ _).trans (filter_subset _ _)
  have pairs : F.card ≤ S.card*B.card := by
    apply pairSize
    intro A h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨mem,i,hi,is⟩ := mem_filter.mp ha
    obtain ⟨j,ne,eq⟩ := partner A hi
    refine ⟨i,is,j,mem_filter.mpr ⟨(mem_filter.mp mem).2 (by rw [eq];simp),?_⟩,eq⟩
    have y : 4*D < ξ i := (mem_filter.mp (mem_filter.mp is).1).2
    have w : t ≤ ξ i/2 := (mem_filter.mp is).2
    have ie : weight ξ A = ξ i+ξ j := by simp [weight,eq,ne]
    linarith
  have cover : meets U S ⊆ P ∪ F := by
    intro A ha
    by_cases m : t < weight ξ A
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ha).1,m⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ha,m⟩)
  have ub := (rankMono J cover).trans ((rankJoin J P F).trans
    (add_le_add le_rfl (rankSize J F)))
  have loss : (F.card:ℝ) ≤ S.card*(e.c₃*U.card/8) := by
    have p : (F.card:ℝ) ≤ S.card*(B.card:ℝ) := by exact_mod_cast pairs
    exact p.trans (mul_le_mul_of_nonneg_left (tinyPartners e s z) (by positivity))
  have u : (U.card:ℝ) ≤ n := by exact_mod_cast (show U.card ≤ n by simpa using card_le_univ U)
  have d := cThreePos e
  have a := mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ e.c₃*S.card)
  rw [← g.2.2.2 t ht]
  change e.c₃*U.card/4*S.card ≤ rank J P
  linarith only [ub,loss,a,v.1 S hu,show 0 ≤ e.c₃*U.card*S.card by positivity]



theorem middleWeight (v : ranks J U e) (g : greedy J U ξ I) (hu : 0 < (U.card:ℝ))
    (h : U.card/(16*e.cut) ≤ ((middle U ξ e.cut).card:ℝ)) :
    e.γ*U.card^2 < ∑ A ∈ I, weight ξ A := by
  let M := middle U ξ e.cut
  have sub : M ⊆ U := filter_subset _ _
  have p : inside M ⊆ (inside U).filter (fun A => 1/4 < weight ξ A) := by
    intro A ha
    have m : A.val ⊆ M := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,m.trans sub⟩,?_⟩
    have a : ∑ _i ∈ A.val, (1/4:ℝ) ≤ weight ξ A :=
      sum_le_sum fun i hi => (mem_filter.mp (m hi)).2.1
    rw [sum_const,nsmul_eq_mul,A.property] at a
    push_cast at a
    linarith
  have a := (v.2 M sub h).trans (rankMono J p)
  rw [g.2.2.2 _ (by norm_num)] at a
  have b : (∑ _A ∈ I.filter (fun A => 1/4 < weight ξ A), (1/4:ℝ)) ≤ ∑ A ∈ I, weight ξ A :=
    (sum_le_sum (fun A hA => (mem_filter.mp hA).2.le)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A hA _ => (g.2.2.1 A hA).le)
  rw [sum_const,nsmul_eq_mul] at b
  have dp := cutPositive e
  have eq := lt_of_lt_of_le e.interior.2.2.2 (min_le_right _ _)
  have f := mul_lt_mul_of_pos_right eq (sq_pos_of_pos hu)
  have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (sq_nonneg e.c)
  have f' : e.γ*U.card^2 < e.c^2*((U.card:ℝ)/(16*e.cut))^2/256 :=
    f.trans_eq (by field_simp)
  change _ ≤ e.c^2*(M.card:ℝ)^2 at d
  linarith only [a,b,f',d,show 0 ≤ e.c^2*(M.card:ℝ)^2 by positivity]



theorem strictWeight (v : ranks J U e) (g : greedy J U ξ I)
    (hu : 0 < (U.card:ℝ)) (s : 0 ≤ ∑ i ∈ U, ξ i)
    (z : ∑ i ∈ U, max (ξ i) 0 = (U.card:ℝ)) :
    e.γ*U.card^2 < ∑ A ∈ I, weight ξ A := by
  have dp := cutPositive e
  rcases sizeAlternative _ dp z with h|h
  · let S := heavy U ξ e.cut
    have l : ∀ i ∈ S, 0 ≤ ξ i/2 := by
      intro i hi
      linarith [(mem_filter.mp hi).2]
    have a := tailCompare S I (fun i => ξ i/2) (weight ξ) (e.c₃*U.card/4)
      0 le_rfl l (heavyCounts v g s z)
    have b : ∑ A ∈ I, max (weight ξ A) 0 = ∑ A ∈ I, weight ξ A :=
      sum_congr rfl fun A ha => max_eq_left (g.2.2.1 A ha).le
    have u : ∑ i ∈ S, ξ i/2 = (∑ i ∈ S, ξ i)/2 := by simp only [div_eq_mul_inv,sum_mul]
    simp only [sub_zero,u,b] at a
    have c := (lt_min_iff.mp e.interior.2.2.2).1
    have hd := cThreePos e
    change (U.card:ℝ)/2 ≤ ∑ i ∈ S, ξ i at h
    linarith only [mul_lt_mul_of_pos_right c (sq_pos_of_pos hu),a,
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ e.c₃*U.card),
      show 0 ≤ e.c₃*U.card^2 by positivity]
  exact middleWeight v g hu h

theorem interiorOfRanks (v : ranks J U e) (hu : 0 < (U.card:ℝ)) : target J U e.γ := by
  have empty : deg U ∅ ∈ hullSet U J := ⟨∅,⟨empty_subset _,by simp⟩,rfl⟩
  apply strictInterior ((Set.toFinite _).image (deg U)) ⟨_,empty⟩
  intro ξ hn
  have hg := e.interior.2.2.1
  by_cases h : 0 ≤ ∑ i, ξ i
  · let P := ∑ i, max (ξ i) 0
    have hp : 0 < P := positiveMass ξ hn h
    let c := (U.card:ℝ)/P
    have hc : 0 < c := div_pos hu hp
    let η := fun i : Fin n => if hi : i ∈ U then c*ξ ⟨i,hi⟩ else 0
    have hi : ∀ i : U, η i = c*ξ i := fun i => by simp [η,i.property]
    have s : 0 ≤ ∑ i ∈ U, η i := by
      rw [← sum_attach,attach_eq_univ]
      simp_rw [hi,← mul_sum]
      exact mul_nonneg hc.le h
    have z : ∑ i ∈ U, max (η i) 0 = (U.card:ℝ) := by
      rw [← sum_attach,attach_eq_univ]
      have id (i : U) : max (η i) 0 = c*max (ξ i) 0 := by
        rw [hi,mul_max_of_nonneg _ _ hc.le,mul_zero]
      simp_rw [id,← mul_sum]
      exact div_mul_cancel₀ _ hp.ne'
    obtain ⟨I,g⟩ := pick J U η
    have w := strictWeight v g hu s z
    refine ⟨deg U I,⟨I,⟨g.1,g.2.1⟩,rfl⟩,?_⟩
    have mul (x : U → ℝ) : c*scalarPair ξ x = scalarPair (fun i : U => η i) x := by
      simp only [scalarPair,hi,mul_sum,mul_assoc]
    apply lt_of_mul_lt_mul_left _ hc.le
    rw [mul,mul,pairing g.1]
    have a : ∑ i ∈ U, η i ≤ (U.card:ℝ) :=
      (sum_le_sum fun i _ => le_max_left (η i) 0).trans_eq z
    rw [← sum_attach,attach_eq_univ] at a
    unfold scalarPair
    rw [← sum_mul]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right a (by positivity :
      0 ≤ e.γ*U.card)).trans_eq (by ring)) w
  refine ⟨_,empty,?_⟩
  simp only [scalarPair,deg,sum_empty,mul_zero,sum_const_zero,← sum_mul]
  exact mul_neg_of_neg_of_pos (lt_of_not_ge h) (by positivity)


end Perm86.P2.Quad.VariableRate
