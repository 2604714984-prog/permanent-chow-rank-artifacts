import PScalarBandFull

/-!
The scalar complementary pairing restricted away from a chosen block
of parents. The weights and the order of the two derivative degrees
are retained. All assertions below refer to the ordinary readings.
-/
noncomputable section
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 1800
namespace Paper1.ScalarBand
open Finset PermExit1 PermExit1.F4_0 PermExit1P3
open Perm86.Merge.W PermExit1P3.Book PermExit1P3.Transport Module LinearMap
open scoped Classical
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}
    (L : ι → Parent K n) (h : 2 ≤ n) (M : Finset ι)

private def projection (E : Finset ι) (j : ℕ) (hj : j ≤ n) (i : E) :
    readingSpace L E j hj →ₗ[K] Qi (L i) j hj where
  toFun x := (show ∀ t : E, Qi (L t) j hj from x) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def pairOn (w : ι → K) (E : Finset ι) (j : ℕ) (hj : j ≤ n) :
    readingSpace L E j hj →ₗ[K] Dual K (readingSpace L E (n-j) (Nat.sub_le n j)) :=
  ∑ i : E, w i • (((qiPair (L i) j hj).toLinearMap.comp (projection L E j hj i)).compl₂
    (projection L E (n-j) (Nat.sub_le n j) i))

private theorem injPair (w : ι → K) (E : Finset ι) (j : ℕ) (hj : j ≤ n)
    (nw : ∀ i ∈ E, w i ≠ 0) : Function.Injective (pairOn L w E j hj) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change (show ∀ t : E, Qi (L t) j hj from x) = fun _ => 0
  funext t
  apply (qiPair (L t) j hj).injective
  rw [map_zero]
  apply LinearMap.ext
  intro y
  let z : ∀ i : E, Qi (L i) (n-j) (Nat.sub_le n j) := Pi.single t y
  let z' : readingSpace L E (n-j) (Nat.sub_le n j) := z
  have hv := LinearMap.congr_fun hx z'
  simp only [pairOn, LinearMap.sum_apply, LinearMap.smul_apply] at hv
  change (∑ i : E, w i * qiPair (L i) j hj (projection L E j hj i x) (z i)) = 0 at hv
  rw [sum_eq_single t] at hv
  · rw [show z t = y from Pi.single_eq_same _ _] at hv
    exact (mul_eq_zero.mp hv).resolve_left (nw t t.2)
  · intro i _ ne
    simp [z,ne]
  · simp

private def ordRead (E : Finset ι) (j : ℕ) (hj : j ≤ n) :
    Op K n j →ₗ[K] readingSpace L E j hj := readings (ordinary L h) E j hj

private theorem dimensionStep {a b c d e f : ℕ} (s : a+d=e) (x : b+e=f) (m : c+d=f) :
    a+b=c := by omega

variable [CharZero K] {w : ι → K}

private theorem restrictedRank (X E : Finset ι) (split : X ∪ E = M)
    (j : ℕ) (hj : j ≤ n) :
    finrank K (range ((ordRead L h E j hj).domRestrict (IP K n j hj ⊓ IF L X j hj))) +
      kRank L h X j hj = kRank L h M j hj := by
  let B := ordRead L h E j hj
  have step := restrict_rank_add B (IP K n j hj ⊓ IF L X j hj)
  have e : IF L X j hj ⊓ IF L E j hj = IF L M j hj := by
    rw [← split]
    ext a
    simp only [Submodule.mem_inf,mem_IF,mem_union]
    grind
  have k : ker B = IF L E j hj := ordinary_ker E j hj L h
  rw [k, inf_assoc, e] at step
  have x := k_add L h X j hj
  have m := k_add L h M j hj
  exact dimensionStep step x m

omit [CharZero K] in
private theorem orthogonal (ht : ∑ i ∈ M, w i • weightedTerm (L i) = (target K n).val)
    (X E : Finset ι) (dis : Disjoint X E) (split : X ∪ E = M) (j : ℕ) (hj : j ≤ n)
    (a : Op K n j) (b : Op K n (n-j))
    (hb : b ∈ IP K n (n-j) (Nat.sub_le n j) ⊓ IF L X (n-j) (Nat.sub_le n j)) :
    pairOn L w E j hj (readings (ordinary L h) E j hj a)
      (readings (ordinary L h) E (n-j) (Nat.sub_le n j) b) = 0 := by
  have van : act b.val (target K n).val = 0 := (mem_Ann _ _ _).mp hb.1
  rw [← ht, ← split, sum_union dis, map_add, map_sum, map_sum,
      sum_eq_zero (s := X) (fun i hi => by
        rw [map_smul]; exact (congrArg (w i • ·) ((mem_IF L X _ _ b).mp hb.2 i hi)).trans (smul_zero _)),
      zero_add] at van
  have s := congrArg (fun y => MvPolynomial.constantCoeff (act a.val y)) van
  simp only [map_sum,map_smul,MvPolynomial.constantCoeff_smul,map_zero] at s
  simp only [pairOn,LinearMap.sum_apply,LinearMap.smul_apply]
  change (∑ i : E, w i • qiPair (L i) j hj (read (L i) j hj a)
      (read (L i) (n-j) (Nat.sub_le n j) b)) = 0
  rw [sum_coe_sort E (fun i => w i • qiPair (L i) j hj (read (L i) j hj a)
      (read (L i) (n-j) (Nat.sub_le n j) b))]
  refine Eq.trans (sum_congr rfl ?_) s
  intro i hi
  rw [qiPair_read, ← act_mul, mul_comm b.val, act_mul]
  rfl

/-- The degree j joint image over E is orthogonal to all complementary
readings over E annihilating both X and the target. This applies to
either of the two endpoint degrees, with the same complementary block. -/
theorem pairBound (ht : ∑ i ∈ M, w i • weightedTerm (L i) = (target K n).val)
    (nw : ∀ i ∈ M, w i ≠ 0) (X E : Finset ι) (dis : Disjoint X E) (split : X ∪ E = M)
    (j : ℕ) (hj : j ≤ n) :
    zRank L h E j hj + kRank L h M (n-j) (Nat.sub_le n j) ≤
      (∑ i ∈ E, Htrue (L i) j hj) + kRank L h X (n-j) (Nat.sub_le n j) := by
  let A := range (readings (ordinary L h) E j hj)
  let D := range ((ordRead L h E (n-j) (Nat.sub_le n j)).domRestrict
    (IP K n (n-j) (Nat.sub_le n j) ⊓ IF L X (n-j) (Nat.sub_le n j)))
  let f := pairOn L w E j hj
  have hf : Function.Injective f := injPair L w E j hj (fun i hi => nw i
    (split ▸ mem_union_right X hi))
  have sub : A.map f ≤ D.dualAnnihilator := by
    rintro _ ⟨_, ⟨a,rfl⟩, rfl⟩
    apply (D.mem_dualAnnihilator _).mpr
    rintro _ ⟨⟨b,hb⟩,rfl⟩
    exact orthogonal L h M ht X E dis split j hj a b hb
  have free : ∀ i : E, Module.Free K (Qi (L i) (n-j) (Nat.sub_le n j)) :=
    fun _ => by unfold Qi; infer_instance
  have finite : FiniteDimensional K (readingSpace L E (n-j) (Nat.sub_le n j)) := by
    unfold readingSpace tupleSpace
    have fi : ∀ i : E, Module.Finite K (Qi (L i) (n-j) (Nat.sub_le n j)) :=
      fun _ => by unfold Qi; infer_instance
    exact inferInstanceAs (Module.Finite K (∀ i : E, Qi (L i) (n-j) (Nat.sub_le n j)))
  have dim : finrank K (readingSpace L E (n-j) (Nat.sub_le n j)) =
      ∑ i ∈ E, Htrue (L i) j hj := by
    change finrank K (∀ i : E, Qi (L i) (n-j) (Nat.sub_le n j)) = _
    rw [finrank_pi_fintype, ← sum_coe_sort E (fun i => Htrue (L i) j hj)]
    exact sum_congr rfl fun i _ => Htrue_complement (L i) j hj
  have le := Submodule.finrank_mono sub
  rw [← (A.equivMapOfInjective f hf).finrank_eq] at le
  have total := Subspace.finrank_add_finrank_dualAnnihilator_eq D
  rw [dim] at total
  have delta : finrank K D + kRank L h X (n-j) (Nat.sub_le n j) =
      kRank L h M (n-j) (Nat.sub_le n j) :=
    restrictedRank L h M X E split (n-j) (Nat.sub_le n j)
  change finrank K A + _ ≤ _
  omega

variable [Fintype ι]

theorem restrictPair (ht : ∑ i ∈ M, w i • weightedTerm (L i) = (target K n).val)
    (nw : ∀ i ∈ M, w i ≠ 0) (X : Finset ι) (hx : X ⊆ M) :
    let b := ledger L h M
    b.z (M \ X) (n/2) + b.k M (endW n true) - b.k X (endW n true) ≤
      (∑ i ∈ M,b.H i) - ∑ i ∈ X,b.H i := by
  intro b
  have split : X ∪ (M \ X) = M := union_sdiff_of_subset hx
  have dis : Disjoint X (M \ X) := disjoint_sdiff
  have bound := pairBound L h M ht nw X _ dis split _ (Nat.div_le_self n 2)
  have sumEq : (∑ i ∈ M,b.H i) = (∑ i ∈ X,b.H i) + ∑ i ∈ M \ X,b.H i :=
    (congrArg (fun S => ∑ i ∈ S,b.H i) split.symm).trans (sum_union dis)
  rw [sumEq,add_sub_cancel_left,sub_le_iff_le_add,zVal L h _ (Nat.div_le_self n 2),
      priced L h _ (show endW n true ≤ n by simp [endW]),
      priced L h _ (show endW n true ≤ n by simp [endW])]
  change (zRank L h (M \ X) (n/2) (by omega):ℝ) + kRank L h M (n-n/2) (by omega) ≤
    (∑ i ∈ M \ X,(Htrue (L i) (n/2) (by omega):ℝ)) + kRank L h X (n-n/2) (by omega)
  exact_mod_cast bound

theorem subaddAway (X : Finset ι) (hx : X ⊆ M) :
    let b := ledger L h M
    b.z M (n/2) ≤ b.z (M \ X) (n/2) + b.z X (n/2) := by
  have le := subadd L h M (M \ X) X _ (Nat.div_le_self n 2)
  rw [sdiff_union_of_subset hx] at le
  exact le

/-- The only input from the hard positions is their band identity.
The early and late full block, widths, and restricted pairing all use
the original products and given weights. -/
theorem batch (hn : 3 ≤ n)
    (ht : ∑ i ∈ M, w i • weightedTerm (L i) = (target K n).val)
    (nw : ∀ i ∈ M, w i ≠ 0)
    {o : Split44 (reads L h) M} (t : Transport o (ledger L h M)) (b : t.BandInput) :
    t.BatchRanks :=
  ⟨fullInput L h M hn,b,widthInput L h M,
    restrictPair L h M ht nw ((reads L h).middle M) (filter_subset ..),
    subaddAway L h M ((reads L h).middle M) (filter_subset ..)⟩

end Paper1.ScalarBand
