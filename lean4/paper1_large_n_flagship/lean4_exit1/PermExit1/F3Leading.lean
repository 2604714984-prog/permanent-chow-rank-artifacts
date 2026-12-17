module

public import PermExit1.F3Axis
public import PermExit1.F3Pivots

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- Triangularity with possible equal weights. -/
theorem triangular {I V W : Type*} [Fintype I] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (u : I → V) (f : V →ₗ[K] W) (test : I → Dual K V) (w : I → ℤ)
    (hk : ∀ x, f x = 0 → ∀ i, test i x = 0)
    (hn : ∀ i, test i (u i) ≠ 0)
    (hw : ∀ i j, test i (u j) ≠ 0 → i = j ∨ w j < w i) :
    Fintype.card I ≤ finrank K (range f) := by
  classical
  have h : LinearIndependent K (fun i ↦ f.rangeRestrict (u i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    by_contra hj
    obtain ⟨i,hi,hm⟩ := exists_min_image (univ.filter (fun k ↦ c k ≠ 0)) w
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    have he : f (∑ k, c k • u k) = 0 := by
      rw [map_sum]
      simp only [map_smul]
      have e := congrArg (fun x : range f ↦ x.val) hc
      simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower] at e
      exact e
    have e := hk _ he i
    rw [map_sum,Fintype.sum_eq_single i] at e
    · rw [map_smul,smul_eq_mul] at e
      exact mul_ne_zero (mem_filter.mp hi).2 (hn i) e
    · intro k hki
      rw [map_smul,smul_eq_mul]
      by_cases hck : c k = 0
      · rw [hck,zero_mul]
      · have h0 : test i (u k) = 0 := by
          by_contra hne
          exact (hw i k hne).resolve_left (Ne.symm hki) |>.not_ge
            (hm k (mem_filter.mpr ⟨mem_univ _,hck⟩))
        rw [h0,mul_zero]
  exact h.fintype_card_le_finrank

def cellWeight (a : Cell n) : ℤ := (a.1.val : ℤ)*n + a.2.val

theorem cellWeight_inj : Function.Injective (cellWeight (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp only [cellWeight] at h
  have e : i.val = k.val := by
    rcases lt_trichotomy i.val k.val with hs|hs|hs
    · have hh := Nat.mul_le_mul_right n hs
      rw [Nat.succ_mul] at hh
      omega
    · exact hs
    · have hh := Nat.mul_le_mul_right n hs
      rw [Nat.succ_mul] at hh
      omega
  rw [e] at h
  exact Prod.ext (Fin.ext e) (Fin.ext (by dsimp;omega))

abbrev Forms (K : Type*) [Field K] (n : ℕ) := Submodule K (Cell n → K)

def Leading (W : Forms K n) (a : Cell n) :=
  ∃ x ∈ W, x a ≠ 0 ∧ ∀ b, x b ≠ 0 → cellWeight b ≤ cellWeight a

def leaders (W : Forms K n) : Finset (Cell n) := by
  classical
  exact univ.filter (Leading W)

theorem lead_mem (W : Forms K n) (a : Cell n) : a ∈ leaders W ↔ Leading W a := by
  classical
  simp [leaders]

theorem leadCard (W : Forms K n) : (leaders W).card = finrank K W := by
  classical
  apply le_antisymm
  · choose u hu hn hw using fun i : leaders W ↦ (lead_mem W i).mp i.property
    have he := triangular (fun i : leaders W ↦ (⟨u i,hu i⟩ : W))
      (LinearMap.id : W →ₗ[K] W)
      (fun i ↦ (LinearMap.proj i.val).domRestrict W) (fun i ↦ -cellWeight i.val)
      (fun x hx i ↦ by rw [show x = 0 from hx,map_zero]) hn
      (fun i j h ↦ by
        have hv := hw j i.val h
        rcases hv.eq_or_lt with he|he
        · exact .inl (Subtype.ext (cellWeight_inj he))
        · exact .inr (neg_lt_neg he))
    rw [Fintype.card_coe] at he
    exact he.trans (finrank_range_le _)
  · let f := (Bridge.select K (Subtype.val : ↥(leaders W) → Cell n)).domRestrict W
    have hi : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).mpr
      intro x hx
      by_contra hn
      obtain ⟨a,ha⟩ := Function.ne_iff.mp (show x.val ≠ 0 from fun e ↦ hn (Subtype.ext e))
      obtain ⟨t,ht,hmax⟩ := exists_max_image (univ.filter (fun i ↦ x.val i ≠ 0)) cellWeight
        ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
      have hm := (mem_filter.mp ht).2
      exact hm (congrFun hx ⟨t,(lead_mem W t).mpr ⟨x,x.property,hm,
        fun i h ↦ hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)⟩⟩)
    have hh := finrank_le_finrank_of_injective hi
    rwa [finrank_pi,Fintype.card_coe] at hh


abbrev Pair (n : ℕ) := Cell n × Cell n

def retained (P : Finset (Cell n)) (x : Pair n) : Prop :=
  x.2 ∉ P ∨ cellWeight x.1 ≤ cellWeight x.2

def pairs (P Q : Finset (Cell n)) : Finset (Pair n) := by
  classical
  exact (P ×ˢ Q).filter (retained P)

theorem pairBoundCount (P Q : Finset (Cell n)) :
    P.card * Q.card ≤ (pairs P Q).card + P.card.choose 2 := by
  classical
  let R := (P ×ˢ Q).filter fun x ↦ ¬ retained P x
  have h (x : Pair n) (hx : x ∈ R) :
      x.1 ∈ P ∧ x.2 ∈ P ∧ cellWeight x.2 < cellWeight x.1 := by
    obtain ⟨hp,hq⟩ := mem_filter.mp hx
    simp only [retained,not_or,not_not,not_le] at hq
    exact ⟨(mem_product.mp hp).1,hq⟩
  have hR : R.card ≤ P.card.choose 2 := by
    rw [← card_powersetCard]
    apply card_le_card_of_injOn (fun x : Pair n ↦ {x.1,x.2})
    · intro x hx
      obtain ⟨ha,hb,hw⟩ := h x hx
      have hne : x.1 ≠ x.2 := by intro he; rw [he] at hw;omega
      exact mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),by simp [hne]⟩
    · intro x hx y hy e
      have hi := (h x hx).2.2
      have hj := (h y hy).2.2
      change ({x.1,x.2} : Finset _) = {y.1,y.2} at e
      have hu : x.1 ∈ ({y.1,y.2} : Finset _) := by rw [← e];simp
      have hv : x.2 ∈ ({y.1,y.2} : Finset _) := by rw [← e];simp
      simp only [mem_insert,mem_singleton] at hu hv
      rcases hu with ha|ha <;> rcases hv with hb|hb <;> first | exact Prod.ext ha hb | rw [ha,hb] at hi; omega
  have he : (pairs P Q).card + R.card = P.card * Q.card := by
    unfold pairs R
    rw [card_filter_add_card_filter_not,card_product]
  omega

def ascending (x : Pair n) : Prop :=
  (x.1.1 < x.2.1 ∧ x.1.2 < x.2.2) ∨ (x.2.1 < x.1.1 ∧ x.2.2 < x.1.2)

theorem uniquePair {P Q : Finset (Cell n)} {x y : Pair n}
    (hx : x ∈ pairs P Q) (hy : y ∈ pairs P Q)
    (h : (x.1 = y.1 ∧ x.2 = y.2) ∨ (x.1 = y.2 ∧ x.2 = y.1)) : x = y := by
  classical
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  unfold retained at hx' hy'
  rcases h with h|⟨ha,hb⟩
  · exact Prod.ext h.1 h.2
  have h₁ := hx'.resolve_left (not_not.mpr (show x.2 ∈ P by rw [hb];exact (mem_product.mp hy).1))
  have h₂ := hy'.resolve_left (not_not.mpr (show y.2 ∈ P by rw [← ha];exact (mem_product.mp hx).1))
  rw [ha,hb] at h₁
  have he := cellWeight_inj (le_antisymm h₁ h₂)
  exact Prod.ext (ha.trans he) (hb.trans he.symm)

end PermExit1.F3
