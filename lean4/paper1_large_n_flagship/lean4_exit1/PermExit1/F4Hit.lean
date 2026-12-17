module

public import PermExit1.F4Order

set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace PermExit1.F4_W
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def IndependentUpTo (P : Parent K n) (k : ℕ) :=
  ∀ S : Finset (Fin n), S.card ≤ k → LinearIndepOn K P (↑S)

def subspace (P : Parent K n) (S : Finset (Fin n)) :=
  Submodule.span K (P '' (S : Set (Fin n)))

def SubprodSpan (P : Parent K n) (l : ℕ) :=
  Submodule.span K (Set.range fun A : Sub (Fin n) l => (subprod P A.val).val)

theorem outside {P : Parent K n} {k} (hp : IndependentUpTo P k)
    (S : Finset (Fin n)) (h : S.card < k) (i) (hi : i ∉ S) : P i ∉ subspace P S := by
  have he := hp (insert i S) (by rw [card_insert_of_notMem hi];omega)
  simpa [subspace,hi,Set.sdiff_singleton_eq_self,Set.insert_sdiff_of_mem] using
    he.notMem_span (show i ∈ (↑(insert i S) : Set (Fin n)) from mem_insert_self _ _)

theorem map_form (f : (Cell n → K) →ₗ[K] (Cell n → K)) (x : Cell n → K) :
    aeval (fun g => (linear K n (f (Pi.single g 1))).val) (linear K n x).val =
    (linear K n (f x)).val := by
  conv_rhs => rw [← (Pi.basisFun K _).sum_repr x]
  simp only [linear_apply,map_sum,map_smul,aeval_X,Pi.basisFun_apply,Pi.basisFun_repr,
    Submodule.coe_sum,Submodule.coe_smul_of_tower]

open scoped Classical in
def hits (P Q : Parent K n) (S : Finset (Fin n)) :=
  univ.filter fun i => Q i ∈ subspace P S

theorem hit_iff (P Q : Parent K n) (S : Finset (Fin n)) (i) :
    i ∈ hits P Q S ↔ Q i ∈ subspace P S := by classical simp [hits]

theorem bottom_hits (P Q : Parent K n) {p l : ℕ} (h : p+l=n)
    (inc : SubprodSpan Q l ≤ SubprodSpan P l) (S : Finset (Fin n)) (hs : S.card = p+1) :
    S.card ≤ (hits P Q S).card := by
  classical
  obtain ⟨U,hu⟩ := (subspace P S).exists_isCompl
  let f := U.projection (subspace P S) hu.symm
  let e := aeval (R := K) (fun g => (linear K n (f (Pi.single g 1))).val)
  have kill (R : Parent K n) (A : Finset (Fin n)) :
      e (subprod R A).val = 0 ↔ ∃ i ∈ A, R i ∈ subspace P S := by
    simp only [subprod,map_prod,prod_eq_zero_iff,e,map_form]
    have hz (i) : (linear K n (f (R i))).val = 0 ↔ R i ∈ subspace P S := by
      rw [← show ker f = subspace P S from Submodule.ker_projection hu.symm,mem_ker]
      exact ⟨fun h => (linear K n).map_eq_zero_iff.mp (Subtype.ext h),
        fun h => by rw [h,map_zero];rfl⟩
    simp_rw [hz]
  have le : SubprodSpan P l ≤ ker e.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,rfl⟩
    apply (kill P A.val).mpr
    have hh : ¬ A.val ⊆ Sᶜ := by
      intro hc
      have ht := card_le_card hc
      rw [A.property,card_compl,Fintype.card_fin] at ht
      have := card_le_univ S
      rw [Fintype.card_fin] at this
      omega
    obtain ⟨i,hi,ht⟩ := not_subset.mp hh
    exact ⟨i,hi,Submodule.subset_span ⟨i,by simpa using ht,rfl⟩⟩
  by_contra! he
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (show l ≤ (hits P Q S)ᶜ.card by
    rw [card_compl,Fintype.card_fin];omega)
  obtain ⟨i,hi,hm⟩ := (kill Q A).mp (le (inc (Submodule.subset_span ⟨⟨A,hc⟩,rfl⟩)))
  exact (mem_compl.mp (ha hi)) ((hit_iff _ _ _ _).mpr hm)

theorem unique_gain {P : Parent K n} {k} (hp : IndependentUpTo P k)
    (S : Finset (Fin n)) (hs : S.card+2 ≤ k) (i j) (hi : i ∉ S) (hj : j ∉ S)
    (ne : i ≠ j) (x : Cell n → K) (h : x ∉ subspace P S)
    (hu : x ∈ subspace P (insert i S)) (hv : x ∈ subspace P (insert j S)) : False := by
  rw [subspace,coe_insert,Set.image_insert_eq,Submodule.mem_span_insert] at hu
  obtain ⟨c,y,hy,he⟩ := hu
  have hc : c ≠ 0 := by intro e; rw [e,zero_smul,zero_add] at he;exact h (he.symm ▸ hy)
  apply outside hp (insert j S) (by rw [card_insert_of_notMem hj];omega) i (by simp [hi,ne])
  have hm : y ∈ subspace P (insert j S) :=
    (show subspace P S ≤ subspace P (insert j S) from
      Submodule.span_mono (Set.image_mono (coe_subset.mpr (subset_insert j S)))) hy
  apply (Submodule.smul_mem_iff _ hc).mp
  have heq : c • P i = x - y := eq_sub_of_add_eq he.symm
  rw [heq]
  exact Submodule.sub_mem _ hv hm

theorem descent {P : Parent K n} (Q : Parent K n) {k} (hp : IndependentUpTo P k)
    (d : ℕ) (hs : d+2 ≤ k) (hd : d+2 ≤ n)
    (next : ∀ S : Finset (Fin n), S.card = d+1 → S.card ≤ (hits P Q S).card)
    (S : Finset (Fin n)) (hS : S.card = d) : S.card ≤ (hits P Q S).card := by
  classical
  let H := hits P Q S
  let G := fun i => hits P Q (insert i S) \ H
  have dis : (↑Sᶜ : Set (Fin n)).PairwiseDisjoint G := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨hu,h⟩ := mem_sdiff.mp ha
    exact unique_gain hp S (by omega) i j (mem_compl.mp hi) (mem_compl.mp hj) ne (Q a)
      (fun hm => h ((hit_iff _ _ _ _).mpr hm)) ((hit_iff _ _ _ _).mp hu)
      ((hit_iff _ _ _ _).mp (mem_sdiff.mp hb).1)
  have bound : (n-d)*(d+1-H.card) ≤ n-H.card := by
    have h₁ : (Sᶜ.biUnion G) ⊆ Hᶜ := by
      intro a ha
      obtain ⟨_,_,h⟩ := mem_biUnion.mp ha
      exact mem_compl.mpr (mem_sdiff.mp h).2
    have h₂ := card_le_card h₁
    rw [card_biUnion dis,card_compl,Fintype.card_fin] at h₂
    apply le_trans _ h₂
    have hc : (∑ _ ∈ Sᶜ, (d+1-H.card)) = (n-d)*(d+1-H.card) := by
      simp [card_compl,hS]
    rw [← hc]
    apply sum_le_sum
    intro i hi
    have he : (insert i S).card = d+1 := by rw [card_insert_of_notMem (mem_compl.mp hi),hS]
    have hh : H ⊆ hits P Q (insert i S) := by
      intro a ha
      rw [hit_iff]
      exact Submodule.span_mono (Set.image_mono (coe_subset.mpr (subset_insert i S)))
        ((hit_iff _ _ _ _).mp ha)
    dsimp only [G]
    rw [card_sdiff_of_subset hh]
    exact Nat.sub_le_sub_right (he ▸ next _ he) _
  change S.card ≤ H.card
  by_contra! h
  have ha : n-H.card = n-d + (d-H.card) := by omega
  rw [show d+1-H.card = 1+(d-H.card) by omega,mul_add,mul_one,ha] at bound
  have := Nat.mul_le_mul_right (d-H.card) (show 2 ≤ n-d by omega)
  omega

theorem W.hit (P Q : Parent K n) {p l : ℕ} (h : p+l=n ∧ 2≤p ∧ 2≤l ∧ p+2≤l+1)
    (hp : IndependentUpTo P (l+1) ∧ IndependentUpTo Q (l+1))
    (eq : SubprodSpan P l = SubprodSpan Q l) :
    ∃ π : Equiv.Perm (Fin n), ∃ u : Fin n → Kˣ, ∀ j, Q (π j) = u j • P j := by
  classical
  have hh (d) (hd : d ≤ p+1) (S : Finset (Fin n)) (hs : S.card = d) :
      S.card ≤ (hits P Q S).card := by
    induction hd using Nat.decreasingInduction generalizing S with
    | self => exact bottom_hits P Q h.1 eq.ge S hs
    | of_succ d le ih => exact descent Q hp.1 d (by omega) (by omega) ih S hs
  have ht (j : Fin n) : ∃ a, ∃ c : Kˣ, Q a = c • P j := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (hits P Q {j}).card by
      have he := hh 1 (by omega) {j} (card_singleton j); rw [card_singleton] at he;exact he)
    rw [hit_iff,subspace,coe_singleton,Set.image_singleton,Submodule.mem_span_singleton] at ha
    obtain ⟨c,hc⟩ := ha
    have hz : c ≠ 0 := by
      intro he
      apply outside hp.2 ∅ (by simp) a (by simp)
      rw [← hc,he,zero_smul]
      exact Submodule.zero_mem _
    exact ⟨a,Units.mk0 c hz,hc.symm⟩
  choose f u hf using ht
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    apply outside hp.1 {j} (by rw [card_singleton];omega) i (by simpa)
    have heq := hf i
    rw [he,hf] at heq
    rw [← (Submodule.smul_mem_iff _ (u i).ne_zero)]
    change u i • P i ∈ _
    rw [← heq]
    exact Submodule.smul_mem _ (u j : K) (Submodule.subset_span ⟨j,by simp,rfl⟩)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),u,hf⟩

end PermExit1.F4_W
