module

public import PermExit1.F3Circuit
public import PermExit1.F3Derived

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset MvPolynomial

variable {K : Type*} [Field K] {n p d e : ℕ} {L : Parent K n}

def byWord (p : ℕ) (z : Sq K (Fin n)) : Layer K (Fin n) p →ₗ[K] Sq K (Fin n) :=
  (sqMul z).comp embedLayer

/-- Restrict input to words disjoint from any nonzero coordinate of z. -/
theorem wordLower (p : ℕ) {z : Sq K (Fin n)} {A : Finset (Fin n)} (ha : z A ≠ 0) :
    (n-A.card).choose p ≤ finrank K (range (byWord p z)) := by
  let I := outsideWords A p
  let u (S : I) : Layer K (Fin n) p :=
    Pi.single (⟨S.val,(mem_powersetCard.mp S.property).2⟩ : Sub (Fin n) p) 1
  let test (S : I) : Dual K (Layer K (Fin n) p) :=
    (LinearMap.proj (S.val ∪ A)).comp (byWord p z)
  have ev (S T : I) : test S (u T) = if T.val ⊆ S.val ∪ A then z ((S.val ∪ A) \ T.val) else 0 := by
    change sqMul z (embedLayer (Pi.single _ (1:K))) _ = _
    rw [singleWord,sqMul_comm,sqMul_unit_apply]
  have h := triangular u (byWord p z) test (fun _ ↦ 0)
    (fun _ h S ↦ by simp [test,h])
    (by
      intro S
      rw [ev,ite_eq_left subset_union_left,union_sdiff_cancel_left (outsideDisjoint S).symm]
      exact ha)
    (by
      intro S T ht
      rw [ev] at ht
      split at ht
      next h =>
        have ts : T.val ⊆ S.val := fun i hi ↦ (mem_union.mp (h hi)).resolve_right
          (fun e ↦ disjoint_left.mp (outsideDisjoint T) e hi)
        exact Or.inl (Subtype.ext (eq_of_subset_of_card_le ts (by
          rw [(mem_powersetCard.mp S.property).2,(mem_powersetCard.mp T.property).2])).symm)
      next => exact (ht rfl).elim)
  simpa only [I,outsideWords,Fintype.card_coe,card_powersetCard,card_compl,Fintype.card_fin] using h

theorem restrictWord (hp : p ≤ n) {z : Sq K (Fin n)} {A : Finset (Fin n)} (ha : z A ≠ 0) :
    (n-A.card).choose p + finrank K (Phi L p hp) ≤
    finrank K (range ((byWord p z).domRestrict (Phi L p hp))) + n.choose p := by
  have h := wordLower p ha
  have a := (byWord p z).finrank_range_add_finrank_ker
  rw [layer_finrank] at a
  have b := restrict_rank_add (byWord p z) (Phi L p hp)
  unfold rk at b
  have q := Submodule.finrank_mono (show Phi L p hp ⊓ ker (byWord p z) ≤ ker (byWord p z) from inf_le_right)
  omega

def slotIn (L : Parent K n) (p : ℕ) (hp : p ≤ n) :
    Phi L p hp →ₗ[K] Sq K (Fin n) := embedLayer.comp (Phi L p hp).subtype

def witnessSpace (L : Parent K n) (p : ℕ) (hp : p ≤ n) (d : ℕ) (z : Poly K n) :=
  ((opSpace K n d).map ((slotMap L).comp (LinearMap.mulLeft K z))).comap (slotIn L p hp)

theorem memWitness (hp : e+d ≤ n) (z : Op K n e) (v : Op K n d) :
    (phi L (e+d) hp).rangeRestrict (mulOp z v) ∈ witnessSpace L (e+d) hp d z.val := by
  exact ⟨v.val,v.property,(embed_phi L (e+d) hp (mulOp z v)).symm⟩

def inflate (L : Parent K n) (p : ℕ) (hp : p ≤ n) (e : ℕ) :
    Layer K (Fin n) e →ₗ[K] Phi L p hp →ₗ[K] Sq K (Fin n) :=
  (sqMul.comp embedLayer).compl₂ (slotIn L p hp)

theorem inflateBound (hp : e+d ≤ n) (z : Op K n e) :
    finrank K (range ((byWord (e+d) (slotMap L z.val)).domRestrict (Phi L (e+d) hp))) ≤
      n.choose e * finrank K (witnessSpace L (e+d) hp d z.val) := by
  let U := witnessSpace L (e+d) hp d z.val
  let f := inflate L (e+d) hp e
  have h := pairBound f U
  rw [layer_finrank] at h
  refine le_trans (Submodule.finrank_mono ?_) h
  rintro _ ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨⟨q,hq⟩,rfl⟩ := hx
  change sqMul (slotMap L z.val) (embedLayer (phi L (e+d) hp ⟨q,hq⟩)) ∈ _
  rw [embed_phi]
  change sqMul (slotMap L z.val) (slotMap L q) ∈ _
  change q ∈ homogeneousSubmodule (Cell n) K (e+d) at hq
  rw [← homogeneousSubmodule_one_pow K (e+d),pow_add,homogeneousSubmodule_one_pow,
    homogeneousSubmodule_one_pow] at hq
  refine Submodule.mul_induction_on hq ?_ ?_
  · intro w hw v hv
    let r : Op K n e := ⟨w,hw⟩
    let t : Op K n d := ⟨v,hv⟩
    have ht := Submodule.apply_mem_map₂ f (show phi L e (by omega) r ∈ ⊤ from Submodule.mem_top)
      (memWitness (L := L) hp z t)
    change sqMul (embedLayer (phi L e _ r)) (embedLayer (phi L (e+d) hp (mulOp z t))) ∈ _ at ht
    rw [embed_phi,embed_phi,mulOp_val,← slotMap_mul] at ht
    rw [← slotMap_mul,mul_left_comm z.val]
    exact ht
  · intro x y hx hy
    rw [map_add,map_add]
    exact Submodule.add_mem _ hx hy

theorem witnessDim (hp : e+d ≤ n) (hn : 1 ≤ n) (he : e ≤ 5) (z : Op K n e)
    (nonzero : slotMap L z.val ≠ 0)
    (big : 100 * finrank K (Phi L (e+d) hp) > 99 * n.choose (e+d))
    (prod : 100 * (n-e).choose (e+d) ≥ 2 * n.choose (e+d)) :
    n.choose (e+d) ≤ 100 * n^5 * finrank K (witnessSpace L (e+d) hp d z.val) := by
  obtain ⟨A,ha⟩ := Function.ne_iff.mp nonzero
  have hA : A.card = e := by
    by_contra h
    exact ha (slotMap_support L z A h)
  have b := restrictWord (L := L) hp ha
  rw [hA] at b
  have bound := (inflateBound (L := L) hp z).trans (Nat.mul_le_mul_right _
    ((Nat.choose_le_pow n e).trans (Nat.pow_le_pow_right hn he)))
  rw [mul_assoc]
  omega

end PermExit1.F3
