module

public import PermExit1.F3Pivots

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Board

variable {K : Type*} [Field K] {n j k : ℕ}

/-- Count only the coordinates of one common pivot set on which a map can be nonzero. -/
theorem supportedRank {M I : Type*} [Fintype I] [AddCommMonoid M] [Module K M]
    (Y : Submodule K (I → K)) (J : Finset I)
    (hi : Function.Injective (evalAt (fun i ↦ (LinearMap.proj i).domRestrict Y) J))
    (f : M →ₗ[K] (I → K)) (h : range f ≤ Y) (P : I → Prop) [DecidablePred P]
    (hz : ∀ x i, ¬ P i → f x i = 0) :
    finrank K (range f) ≤ (J.filter P).card := by
  let g := (Bridge.select K (Subtype.val : ↥(J.filter P) → I)).domRestrict (range f)
  have hg : Function.Injective g := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ e
    let u : Y := ⟨f x,h (mem_range_self _ _)⟩
    let v : Y := ⟨f y,h (mem_range_self _ _)⟩
    have huv : u = v := by
      apply hi
      funext i
      change f x i.val = f y i.val
      by_cases hp : P i.val
      · exact congrFun e ⟨_,mem_filter.mpr ⟨i.property,hp⟩⟩
      · rw [hz _ _ hp,hz _ _ hp]
    exact Subtype.ext (congrArg (fun z : Y ↦ z.val) huv)
  have hle := finrank_le_finrank_of_injective hg
  rwa [finrank_pi,Fintype.card_coe] at hle

abbrev Label (n j k : ℕ) := Sub (Fin n) (j-k) × Sub (Fin n) j

def refillRows (hk : k ≤ j) (B : Sub (Fin n) k) (t : Label n j k) (h : Disjoint B.val t.1.val) :
    At n j := (⟨B.val ∪ t.1.val,by rw [card_union_of_disjoint h,B.property,t.1.property];omega⟩,t.2)

def deleteRows (hk : k ≤ j) (S : Submodule K (Hom K n j)) (B : Sub (Fin n) k) :
    S →ₗ[K] (Label n j k → K) :=
  LinearMap.pi fun t ↦ if h : Disjoint B.val t.1.val then
    boardEval S (refillRows hk B t h) else 0

theorem rowDetect (hk : k ≤ j) (S : Submodule K (Hom K n j)) (B : Sub (Fin n) k)
    (x : S) (hx : deleteRows hk S B x = 0) (T : At n j) (ht : B.val ⊆ T.1.val) :
    boardEval S T x = 0 := by
  let t : Label n j k := (⟨T.1.val \ B.val,by
    rw [card_sdiff_of_subset ht,T.1.property,B.property]⟩,T.2)
  have h : Disjoint B.val t.1.val := disjoint_sdiff_self_right
  have hr : refillRows hk B t h = T :=
    Prod.ext (Subtype.ext (union_sdiff_of_subset ht)) rfl
  have e := congrFun hx t
  rw [deleteRows,pi_apply,dite_eq_left h,hr] at e
  exact e

/-- Each label represents the sum over all choices of deleted columns.
    Its physical columns and auxiliary columns together recover the original column set. -/
def labelExpand (K : Type*) [Field K] (n j k : ℕ) :
    (Label n j k → K) →ₗ[K] (At n (j-k) × Sub (Fin n) k → K) :=
  LinearMap.pi fun t ↦ if h : (t.1.2.val ∪ t.2.val).card = j then
    LinearMap.proj (t.1.1,⟨_,h⟩) else 0

theorem expandInj (hk : k ≤ j) : Function.Injective (labelExpand K n j k) := by
  intro x y he
  funext t
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (s := t.2.val)
    (show k ≤ t.2.val.card by rwa [t.2.property])
  let r : At n (j-k) × Sub (Fin n) k :=
    ((t.1,⟨t.2.val \ A,by rw [card_sdiff_of_subset ha,t.2.property,hc]⟩),⟨A,hc⟩)
  have hu : r.1.2.val ∪ r.2.val = t.2.val := sdiff_union_of_subset ha
  have h := hu.trans (rfl : t.2.val = _)
  have hs := congrArg Finset.card h |>.trans t.2.property
  have e := congrFun he r
  have eq : (r.1.1,⟨_,hs⟩) = t := Prod.ext rfl (Subtype.ext hu)
  rw [labelExpand, pi_apply,pi_apply,dite_eq_left hs,eq] at e
  exact e

def labelImage (hk : k ≤ j) (S : Submodule K (Hom K n j)) :=
  ⨆ B : Sub (Fin n) k, range (deleteRows hk S B)

theorem labelDoubleCount [CharZero K] (hk : k ≤ j) (hj : j ≤ n) (S : Submodule K (Hom K n j))
    (hs : S ≤ range (polarMap (target K n) j hj)) :
    finrank K S * j.choose k ≤ finrank K (labelImage hk S) * (n-(j-k)).choose k := by
  obtain ⟨I,hi,_,hin⟩ := boardPivots hj S hs
  let Y := labelImage hk S
  obtain ⟨J,hJ,hout,_⟩ := pivots (K := K)
    (fun i : Label n j k ↦ (LinearMap.proj i).domRestrict Y)
    (fun x hx ↦ Subtype.ext (funext hx))
  have h (B : Sub (Fin n) k) :
      (I.filter fun T ↦ B.val ⊆ T.1.val).card ≤
      (J.filter fun t ↦ Disjoint B.val t.1.val).card := by
    apply (pivotLower (boardEval S) I hin _ (deleteRows hk S B) (rowDetect hk S B)).trans
    apply supportedRank Y J hout _ (le_iSup (fun A ↦ range (deleteRows hk S A)) B)
    intro x i hn
    rw [deleteRows, pi_apply,dite_eq_right hn]
    rfl
  have he := sum_le_sum (s := univ) (fun B _ ↦ h B)
  simp only [card_filter] at he
  rw [sum_comm,sum_comm (s := univ) (t := J)] at he
  have e (T : At n j) : (∑ B : Sub (Fin n) k, if B.val ⊆ T.1.val then 1 else 0) =
      j.choose k := by rw [← card_filter,countBelow,T.1.property]
  have f (t : Label n j k) : (∑ B : Sub (Fin n) k, if Disjoint B.val t.1.val then 1 else 0) =
      (n-(j-k)).choose k := by
    have hh := countBelow t.1.valᶜ k
    rw [card_compl,Fintype.card_fin,t.1.property, card_filter] at hh
    simpa only [subset_compl_iff_disjoint_right] using hh
  simp_rw [e,f] at he
  rwa [sum_const,sum_const,smul_eq_mul,smul_eq_mul,hi,hJ] at he


def wordRows (hk : k ≤ j) (S : Submodule K (Hom K n j)) (w : Fin k → Fin n) :
    S →ₗ[K] (Label n j k → K) :=
  if h : (univ.image w).card = k then deleteRows hk S ⟨_,h⟩ else 0

def allLabels (hk : k ≤ j) (S : Submodule K (Hom K n j)) :
    ((Fin k → Fin n) → S) →ₗ[K] (Label n j k → K) :=
  ∑ w : Fin k → Fin n, (wordRows hk S w).comp (LinearMap.proj w)

theorem labelsCover (hk : k ≤ j) (S : Submodule K (Hom K n j)) :
    labelImage hk S ≤ range (allLabels hk S) := by
  apply iSup_le
  intro B y hy
  obtain ⟨x,rfl⟩ := hy
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe B.val).trans B.property)).symm
  let w : Fin k → Fin n := fun i ↦ (e i).val
  have h : univ.image w = B.val := by
    ext i
    simp only [mem_image,mem_univ,true_and]
    exact ⟨by rintro ⟨a,rfl⟩; exact (e a).property, fun hi ↦
      ⟨e.symm ⟨i,hi⟩,by simp [w]⟩⟩
  refine ⟨Pi.single w x,?_⟩
  rw [allLabels,LinearMap.sum_apply,Fintype.sum_eq_single w]
  · simp only [comp_apply,proj_apply,Pi.single_eq_same]
    have hc := (congrArg Finset.card h).trans B.property
    rw [wordRows,dite_eq_left hc,show (⟨_,hc⟩ : Sub (Fin n) k) = B from Subtype.ext h]
  · intro v hv
    simp [Pi.single_eq_of_ne hv]

/-- Board coefficients after dividing the sum over bijections by the word factorial. -/
def Tmap (hk : k ≤ j) (S : Submodule K (Hom K n j)) :=
  ((k.factorial : K)⁻¹ * (Fintype.card (Equiv.Perm (Fin k)) : K)) •
    (labelExpand K n j k).comp (allLabels hk S)

theorem tRank [CharZero K] (hk : k ≤ j) (S : Submodule K (Hom K n j)) :
    finrank K (labelImage hk S) ≤ finrank K (range (Tmap hk S)) := by
  rw [Tmap,Fintype.card_perm,Fintype.card_fin,inv_mul_cancel₀
    (show (k.factorial : K) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero k),one_smul]
  apply (Submodule.finrank_mono (labelsCover hk S)).trans
  let f := allLabels hk S
  let g := (labelExpand K n j k).domRestrict (range f)
  have hg : Function.Injective g := fun _ _ he ↦ Subtype.ext (expandInj hk he)
  have hr : range g ≤ range ((labelExpand K n j k).comp f) := by
    rintro _ ⟨⟨_,x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩
  exact (finrank_le_finrank_of_injective (f := g.rangeRestrict)
    (fun x y e ↦ hg (congrArg Subtype.val e))).trans (Submodule.finrank_mono hr)


/-- Free columns indexed by the entire target image, hence independent of the
    choice of section to simultaneous annihilators. -/
theorem imageLabelCount [CharZero K] {ι : Type*} (L : ι → Parent K n) (E : Finset ι)
    (s ℓ v d : ℕ) (hs : 1 ≤ s ∧ 2*s ≤ ℓ ∧ ℓ ≤ n)
    (hd : d = n.choose ℓ) (hv : v = n-ℓ+2*s) :
    v + (ℓ-2*s) = n ∧
    let S := range ((polarMap (target K n) v (by omega)).domRestrict
      (IF L E (n-v) (Nat.sub_le _ _)))
    d * finrank K S ≤ n.choose v * finrank K (range (Tmap (by omega : 2*s ≤ v) S)) := by
  refine ⟨by omega,?_⟩
  intro S
  have hk : 2*s ≤ v := by omega
  have he := labelDoubleCount hk (by omega : v ≤ n) S (by
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩)
  have hh := Nat.choose_mul (n := n) (k := v) (s := v-2*s) (Nat.sub_le _ _)
  rw [Nat.choose_symm hk,show v-(v-2*s) = 2*s by omega,
    show v-2*s = n-ℓ by omega,Nat.choose_symm hs.2.2,Nat.sub_sub_self hs.2.2] at hh
  rw [show n-(v-2*s) = ℓ by omega] at he
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hs.2.1)
  calc
    _ = n.choose v * v.choose (2*s) * finrank K S := by rw [hh,hd]; ring
    _ = n.choose v * (finrank K S * v.choose (2*s)) := by ring
    _ ≤ n.choose v * (finrank K (range (Tmap hk S)) * ℓ.choose (2*s)) :=
      Nat.mul_le_mul_left _ (he.trans (Nat.mul_le_mul_right _ (tRank hk S)))
    _ = _ := by ring


/-- All coefficient vectors of a chosen lifted basis, separately for each
    ordered row word. Even a repeated row has its own copy of the basis. -/
def liftedColumns {Y : Type*} [AddCommMonoid Y] [Module K Y] (f : Y →ₗ[K] Hom K n j)
    (sec : range f →ₗ[K] Y) {I : Type*} [Fintype I] (cols : Basis I K (range f)) (k : ℕ) :
    ((Fin k → Fin n) → I → K) →ₗ[K] ((Fin k → Fin n) → range f) :=
  LinearMap.pi fun w ↦ f.rangeRestrict.comp
    (sec.comp (cols.equivFun.symm.toLinearMap.comp (LinearMap.proj w)))

theorem liftedLabels {Y : Type*} [AddCommMonoid Y] [Module K Y] (f : Y →ₗ[K] Hom K n j)
    (sec : range f →ₗ[K] Y) (lift : ∀ x, f.rangeRestrict (sec x) = x)
    {I : Type*} [Fintype I] (cols : Basis I K (range f)) (hk : k ≤ j) :
    range ((Tmap hk (range f)).comp (liftedColumns f sec cols k)) =
      range (Tmap hk (range f)) := by
  have sur : Function.Surjective (liftedColumns f sec cols k) := by
    intro x
    refine ⟨fun w ↦ cols.equivFun (x w),?_⟩
    funext w
    change f.rangeRestrict (sec (cols.equivFun.symm (cols.equivFun (x w)))) = _
    rw [LinearEquiv.symm_apply_apply,lift]
  exact range_comp_of_range_eq_top _ (range_eq_top.mpr sur)

def AllLabelRanks {Y : Type*} [AddCommMonoid Y] [Module K Y]
    (f : Y →ₗ[K] Hom K n j) (hk : k ≤ j) (d : ℕ) : Prop :=
  ∀ (sec : range f →ₗ[K] Y), (∀ x, f.rangeRestrict (sec x) = x) →
    ∀ {I : Type*} [Fintype I] (cols : Basis I K (range f)),
      d * finrank K (range f) ≤ n.choose j * finrank K (range
        ((Tmap hk (range f)).comp (liftedColumns f sec cols k)))

theorem labelsFromImage {Y : Type*} [AddCommMonoid Y] [Module K Y]
    (f : Y →ₗ[K] Hom K n j) (hk : k ≤ j) (d : ℕ)
    (h : d * finrank K (range f) ≤ n.choose j * finrank K (range (Tmap hk (range f)))) :
    AllLabelRanks f hk d := by
  intro sec he I _ cols
  rw [liftedLabels f sec he cols]
  exact h

/-- The same estimate for the image coordinates and for arbitrary choices
    of a section and of a basis of its target. -/
theorem labelCount [CharZero K] {ι : Type*} (L : ι → Parent K n) (E : Finset ι)
    (s ℓ v d : ℕ) (hs : 1 ≤ s ∧ 2*s ≤ ℓ ∧ ℓ ≤ n)
    (hd : d = n.choose ℓ) (hv : v = n-ℓ+2*s) :
    v + (ℓ-2*s) = n ∧
    let f := (polarMap (target K n) v (by omega)).domRestrict
      (IF L E (n-v) (Nat.sub_le _ _))
    let S := range f
    d * finrank K S ≤ n.choose v * finrank K (range (Tmap (by omega : 2*s ≤ v) S)) ∧
    AllLabelRanks f (by omega : 2*s ≤ v) d := by
  obtain ⟨h,b⟩ := imageLabelCount L E s ℓ v d hs hd hv
  refine ⟨h,?_⟩
  intro f S
  exact ⟨b,labelsFromImage f (by omega : 2*s ≤ v) d b⟩

end PermExit1.F3
