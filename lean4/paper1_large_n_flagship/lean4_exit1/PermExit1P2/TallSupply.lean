module

public import PermExit1P2.TallTrim

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

variable {Z : Space K n d} {X : Space K n 1} {J : Space K n 2}
    {D : ℕ} {cut : ℝ}

theorem discard (V : Space K n d) (R H B : Flags n) :
    let U := Rᶜ \ H
    dim V ≤ rank (clean V R) (inside d (U \ B)) +
      ((R.card:ℝ)+H.card)*(n-1).choose (d-1) + (B.card:ℝ)*(U.card-1).choose (d-1) := by
  intro U
  let W := clean V R
  let F := inside d (U \ B)
  let T := meets d univ H ∪ meets d U B
  have p : univ ⊆ F ∪ T ∪ meets d univ R := by
    intro A _
    by_cases r : ∃ i ∈ A.val, i ∈ R
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,subset_univ _⟩,r⟩)
    apply mem_union_left
    by_cases h : ∃ i ∈ A.val, i ∈ H
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,subset_univ _⟩,h⟩))
    have u : A.val ⊆ U := fun i hi => mem_sdiff.mpr
      ⟨mem_compl.mpr fun a => r ⟨i,hi,a⟩,fun a => h ⟨i,hi,a⟩⟩
    by_cases b : ∃ i ∈ A.val, i ∈ B
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,u⟩,b⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fun i hi =>
      mem_sdiff.mpr ⟨u hi,fun a => b ⟨i,hi,a⟩⟩⟩)
  have z : rank W (F ∪ meets d univ R) = rank W F := by
    unfold rank
    rw [coe_union,Set.image_union,span_union,sup_eq_left.mpr]
    apply span_le.mpr
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨i,hi,hr⟩ := (mem_filter.mp hA).2
    rw [show col W A = 0 from LinearMap.ext fun x => cleanZero x.property A hr hi]
    exact zero_mem _
  have h := subRank W (F ∪ meets d univ R) T (by rw [union_right_comm];exact p)
  rw [z] at h
  have b := (card_union_le _ _).trans (Nat.add_le_add (touchCap d univ H) (touchCap d U B))
  rw [card_univ,Fintype.card_fin] at b
  have k : (T.card:ℝ) ≤ H.card*((n-1).choose (d-1):ℝ)+B.card*((U.card-1).choose (d-1):ℝ) :=
    by exact_mod_cast b
  unfold W F at h
  linarith only [h,k,trimLoss V R]

theorem oddSupply (Z : Space K n d) {B : Flags n} (l : ∀ i ∈ U \ B, -cut ≤ ξ i)
    (eq : U = Rᶜ \ H)
    (odd : ((R.card:ℝ)+H.card)*(n-1).choose (d-1)+
      ((B.card:ℝ)+D)*(U.card-1).choose (d-1) ≤ (etaZ:ℝ)*n^d/2)
    (dense : (etaZ:ℝ)*n^d ≤ dim Z) (ep : 0 < (etaZ:ℝ)) :
    supply (clean Z R) (U \ B) ξ (d*(-cut)) D ((etaZ:ℝ)/2*U.card^d) := by
  intro A hA
  have g := discard Z R H B
  dsimp only at g
  rw [← eq] at g
  have a := headRank (clean Z R) (U \ B) ξ (d*(-cut)) (inside d (U \ B))
    (fun W h => ⟨(mem_filter.mp h).2,floorWeight ξ l W (mem_filter.mp h).2⟩)
  have h := headCap (clean Z R) (U \ B) ξ (d*(-cut)) A
  have y : (A.card:ℝ)*((U \ B).card-1).choose (d-1) ≤ (D:ℝ)*(U.card-1).choose (d-1) := by
    have e : (U \ B).card ≤ U.card := card_le_card sdiff_subset
    exact_mod_cast Nat.mul_le_mul hA (Nat.choose_le_choose _ (Nat.sub_le_sub_right e 1))
  have u : (U.card:ℝ) ≤ n := by exact_mod_cast (show U.card ≤ n by simpa using card_le_univ U)
  linarith only [a,g,h,y,dense,odd,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u d) ep.le]

theorem quadSupply (law : Quad.Nested L J) {S G : Flags n} (sub : S ⊆ G) (u : G ⊆ U)
    {t a : ℝ} (lo : ∀ i ∈ S, t ≤ ξ i) (pos : 0 < c)
    (wide : c*S.card/8 ≤ dim (slotSpan L S))
    (size : a ≤ (c*S.card/8)^2/4-S.card-R.card*(n:ℝ)-D*U.card) :
    supply (clean J R) G ξ (2*t) D a := by
  intro A hA
  have p := Quad.rankMono J (show Quad.meets S S ⊆ Quad.inside S from filter_subset _ _)
  have j := (Quad.rankRestrict (show Quad.clean J R ≤ J from inf_le_left) (Quad.inside S)).trans
    (add_le_add le_rfl (Quad.cleanLoss J R))
  have z : Quad.rank (Quad.clean J R) (Quad.inside S) ≤ (heads (clean J R) G ξ (2*t)).card :=
    headRank (clean J R) G ξ (2*t) (inside 2 S) (fun W h => ⟨(mem_filter.mp h).2.trans sub,
      by simpa using floorWeight ξ lo W (mem_filter.mp h).2⟩)
  have h := headCap (clean J R) G ξ (2*t) A
  have e : (A.card:ℝ)*((G.card-1).choose (2-1):ℝ) ≤ (D:ℝ)*U.card := by
    rw [show 2-1=1 by decide,Nat.choose_one_right]
    exact_mod_cast Nat.mul_le_mul hA ((Nat.sub_le _ _).trans (card_le_card u))
  linarith only [law S S (Subset.refl _),p,j,z,h,e,size,
    pow_le_pow_left₀ (by positivity) wide 2]
