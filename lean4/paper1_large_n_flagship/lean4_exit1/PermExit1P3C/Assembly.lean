module

public import PermExit1P3C.RunAndGrowth

@[expose] public section

namespace PermExit1P3C

open scoped BigOperators
open Module

universe u v

/-! ### Helper lemmas for aligned range telescoping and `TRun` partitions -/

theorem sum_aligned_range_telescope (a b : ℕ) (hle : a ≤ b) (hmod : a % 2 = b % 2) (f : ℕ → ℝ) :
    ∑ j ∈ (Finset.range b).filter (fun j => j % 2 = b % 2 ∧ a ≤ j), (f (j + 2) - f j) =
      f b - f a := by
  set k := (b - a) / 2
  have himg : (Finset.range b).filter (fun j => j % 2 = b % 2 ∧ a ≤ j) =
      (Finset.range k).image (fun t => a + 2 * t) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hjb, hjmod, hja⟩
      refine ⟨(j - a) / 2, ?_, ?_⟩ <;> omega
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, ?_, ?_⟩ <;> omega
  rw [himg, Finset.sum_image]
  · have hEq : ∀ t : ℕ, f (a + 2 * t + 2) - f (a + 2 * t) =
        f (a + 2 * (t + 1)) - f (a + 2 * t) := fun t => by ring_nf
    simp_rw [hEq]
    rw [Finset.sum_range_sub (fun t => f (a + 2 * t)) k]
    have htop : a + 2 * k = b := by unfold k; omega
    rw [htop]
    simp
  · intro x _ y _ hxy
    dsimp only at hxy
    omega

theorem earlySources_eq_aligned (n : ℕ) (W : TWindowBounds n) (α : ArmT) :
    earlySources n α =
      (Finset.range (cutDeg n α)).filter (fun j => j % 2 = cutDeg n α % 2 ∧ endDeg n α % 2 ≤ j) := by
  have hcut_le : cutDeg n α ≤ endDeg n α :=
    le_trans (W.cut.2.2.2 α) (le_trans (W.heads α).2.1 (W.heads α).2.2.1)
  have hcut_mod : cutDeg n α % 2 = endDeg n α % 2 := alignUp_mod2 _ _
  ext j
  simp only [earlySources, armSources, Finset.mem_filter, Finset.mem_range]
  omega

theorem lateSources_eq_aligned (n : ℕ) (α : ArmT) :
    lateSources n α =
      (Finset.range (endDeg n α)).filter (fun j => j % 2 = endDeg n α % 2 ∧ cutDeg n α ≤ j) := by
  ext j
  simp only [lateSources, armSources, Finset.mem_filter, Finset.mem_range]
  tauto

theorem earlySources_disj_lateSources (n : ℕ) (α : ArmT) :
    Disjoint (earlySources n α) (lateSources n α) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  have hlt := (Finset.mem_filter.mp h1).2
  have hge := (Finset.mem_filter.mp h2).2
  omega

theorem earlySources_union_lateSources (n : ℕ) (α : ArmT) :
    earlySources n α ∪ lateSources n α = armSources n α := by
  ext j
  simp only [earlySources, lateSources, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    by_cases hlt : j < cutDeg n α
    · exact Or.inl ⟨h, hlt⟩
    · exact Or.inr ⟨h, by omega⟩

theorem offBandSources_disj_bandSources (n : ℕ) (α : ArmT) :
    Disjoint (offBandSources n α) (bandSources n α) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  have hlt := (Finset.mem_filter.mp h1).2
  have hge := (Finset.mem_filter.mp h2).2
  omega

theorem offBandSources_union_bandSources (n : ℕ) (α : ArmT) :
    offBandSources n α ∪ bandSources n α = armSources n α := by
  ext j
  simp only [offBandSources, bandSources, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    by_cases hlt : j < headDeg n α
    · exact Or.inl ⟨h, hlt⟩
    · exact Or.inr ⟨h, by omega⟩

theorem offNarrowSources_disj_narrowBandSources (n : ℕ) (α : ArmT) :
    Disjoint (offNarrowSources n α) (narrowBandSources n α) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  have hlt := (Finset.mem_filter.mp h1).2
  have hge := (Finset.mem_filter.mp h2).2
  omega

theorem offNarrowSources_union_narrowBandSources (n : ℕ) (α : ArmT) :
    offNarrowSources n α ∪ narrowBandSources n α = armSources n α := by
  ext j
  simp only [offNarrowSources, narrowBandSources, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    by_cases hlt : j < narrowHeadDeg n α
    · exact Or.inl ⟨h, hlt⟩
    · exact Or.inr ⟨h, by omega⟩

theorem narrowBandSources_subset_bandSources (n : ℕ) (W : TWindowBounds n) (α : ArmT) :
    narrowBandSources n α ⊆ bandSources n α := by
  intro j hj
  simp only [narrowBandSources, bandSources, Finset.mem_filter] at hj ⊢
  have hle := (W.heads α).2.1
  exact ⟨hj.1, le_trans hle hj.2⟩

theorem TRun.head_le {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    headDeg n α ≤ n := by
  have h1 := U.window.heads α
  have h2 := U.end_le α
  omega

theorem TRun.cut_le {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    cutDeg n α ≤ n := by
  have h1 := U.window.cut.2.2.2 α
  have h2 := U.head_le α
  omega

theorem TRun.tCut_le {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) :
    tCut n ≤ n := le_of_lt U.ce.cut.2.1

theorem TRun.endDim_eq_arm {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    Cbin n (endDeg n α) = endDim n := by
  cases α
  · rfl
  · exact U.window.ends.2.2.2.2.symm

theorem TRun.Tloss_union {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) {E F : Finset ι} (hdisj : Disjoint E F) :
    U.Tloss (E ∪ F) = U.Tloss E + U.Tloss F := by
  have hE := U.Hsum_le_mul E
  have hF := U.Hsum_le_mul F
  have hEF : U.Hsum (E ∪ F) = U.Hsum E + U.Hsum F := by
    unfold TRun.Hsum
    exact Finset.sum_union hdisj
  have hcard : (E ∪ F).card = E.card + F.card := Finset.card_union_of_disjoint hdisj
  unfold TRun.Tloss
  rw [hEF, hcard, mul_add]
  omega

theorem TRun.Tloss_D_eq_zero {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) :
    U.Tloss U.D = 0 := by
  unfold TRun.Tloss TRun.Hsum
  have hsum : ∑ i ∈ U.D, slot.Htrue i (endDeg n .ordArm) = endDim n * U.D.card := by
    have hpt : ∀ i ∈ U.D, slot.Htrue i (endDeg n .ordArm) = endDim n := fun i hi => by
      have hfull : slot.FullAt (L i) := ((U.mem_D i).mp hi).2
      exact slot.FullAt_Htrue i (endDeg n .ordArm) (U.end_le .ordArm) hfull
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum, Nat.sub_self]

theorem TRun.arm_interval_valid {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) {j k : ℕ}
    (hj : j ∈ armSources n α) (hk : k ≤ n) :
    ∀ m, j ≤ m → m ≤ k → (U.families α).valid m := by
  intro m hm1 hm2
  cases α with
  | ordArm =>
    change m ≤ n
    omega
  | tagArm =>
    have hjv : 1 ≤ j ∧ j ≤ n := U.arm_valid .tagArm hj
    change 1 ≤ m ∧ m ≤ n
    omega

/-! ### `L161` item 7 & Contract 20/25: `alongSum` and `telescope26` -/

/-- Exact sequential sum `∑ i along B after A, f E i`, cancelling `A` first and then stepping along `B`. -/
def alongSum {ι : Type v} [DecidableEq ι] (f : Finset ι → ι → ℝ) : Finset ι → List ι → ℝ
  | _, [] => 0
  | A, x :: xs => f A x + alongSum f (insert x A) xs

theorem alongSum_sub {ι : Type v} [DecidableEq ι] (f g : Finset ι → ι → ℝ)
    (A : Finset ι) (B : List ι) :
    alongSum (fun E i => f E i - g E i) A B = alongSum f A B - alongSum g A B := by
  induction B generalizing A with
  | nil => simp [alongSum]
  | cons x xs ih =>
    simp only [alongSum, ih]
    ring

theorem alongSum_div {ι : Type v} [DecidableEq ι] (f : Finset ι → ι → ℝ) (c : ℝ)
    (A : Finset ι) (B : List ι) :
    alongSum (fun E i => f E i / c) A B = alongSum f A B / c := by
  induction B generalizing A with
  | nil => simp [alongSum]
  | cons x xs ih =>
    simp only [alongSum, ih, add_div]

theorem alongSum_nonneg {ι : Type v} [DecidableEq ι] (f : Finset ι → ι → ℝ)
    (A : Finset ι) (B : List ι) (hnd : B.Nodup) (hdisj : Disjoint A B.toFinset)
    (hnn : ∀ (E : Finset ι) (x : ι), x ∈ B → x ∉ E → 0 ≤ f E x) :
    0 ≤ alongSum f A B := by
  induction B generalizing A with
  | nil => simp [alongSum]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx_notA : x ∉ A := by
      intro hxA
      exact Finset.disjoint_left.mp hdisj hxA (by simp)
    have hdisj' : Disjoint (insert x A) xs.toFinset := by
      rw [Finset.disjoint_left]
      intro y hy hyxs
      rcases Finset.mem_insert.mp hy with rfl | hyA
      · exact hnd.1 (List.mem_toFinset.mp hyxs)
      · exact Finset.disjoint_left.mp hdisj hyA (by simp [List.mem_toFinset.mp hyxs])
    have h1 : 0 ≤ f A x := hnn A x (by simp) hx_notA
    have h2 : 0 ≤ alongSum f (insert x A) xs :=
      ih (insert x A) hnd.2 hdisj' (fun E y hy => hnn E y (List.mem_cons_of_mem x hy))
    simp only [alongSum]
    linarith

theorem alongSum_telescope_nat {ι : Type v} [DecidableEq ι]
    (φ : Finset ι → ℕ) (δ : Finset ι → ι → ℕ)
    (hstep : ∀ E i, φ (insert i E) = φ E + δ E i)
    (A : Finset ι) (B : List ι) :
    alongSum (fun E i => (δ E i : ℝ)) A B = (φ (A ∪ B.toFinset) : ℝ) - (φ A : ℝ) := by
  induction B generalizing A with
  | nil => simp [alongSum]
  | cons x xs ih =>
    simp only [alongSum]
    rw [ih (insert x A)]
    have hunion : insert x A ∪ xs.toFinset = A ∪ (x :: xs).toFinset := by
      ext y; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto
    rw [hunion]
    have hstR : (φ (insert x A) : ℝ) = (φ A : ℝ) + (δ A x : ℝ) := by
      exact_mod_cast hstep A x
    linarith

theorem alongSum_eq_sum_get {ι : Type v} [DecidableEq ι] (f : Finset ι → ι → ℝ)
    (A : Finset ι) (B : List ι) :
    alongSum f A B =
      ∑ k : Fin B.length, f (A ∪ (B.take k.1).toFinset) (B.get k) := by
  induction B generalizing A with
  | nil => simp [alongSum]
  | cons x xs ih =>
    simp only [alongSum]
    rw [ih (insert x A)]
    change f A x + ∑ k : Fin xs.length, f (insert x A ∪ (xs.take k.1).toFinset) (xs.get k) =
      ∑ k : Fin (xs.length + 1), f (A ∪ ((x :: xs).take k.1).toFinset) ((x :: xs).get k)
    rw [Fin.sum_univ_succ]
    congr 1
    · simp
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      have hset : insert x A ∪ (xs.take k.1).toFinset = A ∪ ((x :: xs).take (k.1 + 1)).toFinset := by
        ext y
        simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        tauto
      rw [hset]
      rfl

theorem list_eq_of_nodup_mem_sorted {ι : Type v} {k : ι → ℕ}
    (_hk_inj : Function.Injective k) {l₁ l₂ : List ι}
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂)
    (hs₁ : l₁.Pairwise (fun a b => k a < k b))
    (hs₂ : l₂.Pairwise (fun a b => k a < k b)) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have hy : y ∈ ([] : List ι) := (hmem y).mpr (by simp)
      simp at hy
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      have hx : x ∈ ([] : List ι) := (hmem x).mp (by simp)
      simp at hx
    | cons y ys =>
      rw [List.pairwise_cons] at hs₁ hs₂
      have hxy : x = y := by
        have hx_in : x ∈ y :: ys := (hmem x).mp (by simp)
        have hy_in : y ∈ x :: xs := (hmem y).mpr (by simp)
        rcases List.mem_cons.mp hx_in with h1 | h1
        · exact h1
        · rcases List.mem_cons.mp hy_in with h2 | h2
          · exact h2.symm
          · have hlt1 : k y < k x := hs₂.1 x h1
            have hlt2 : k x < k y := hs₁.1 y h2
            omega
      subst hxy
      congr 1
      apply ih
      · intro z
        constructor
        · intro hz
          have hz' : z ∈ x :: ys := (hmem z).mp (List.mem_cons_of_mem x hz)
          rcases List.mem_cons.mp hz' with rfl | hzy
          · exact absurd (hs₁.1 z hz) (lt_irrefl _)
          · exact hzy
        · intro hz
          have hz' : z ∈ x :: xs := (hmem z).mpr (List.mem_cons_of_mem x hz)
          rcases List.mem_cons.mp hz' with rfl | hzx
          · exact absurd (hs₂.1 z hz) (lt_irrefl _)
          · exact hzx
      · exact hs₁.2
      · exact hs₂.2

theorem inducedList_pairwise_lt {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : IndexOrder ι) (E : Finset ι) :
    (e.inducedList E).Pairwise (fun a b => (e.enum.symm a).val < (e.enum.symm b).val) := by
  unfold IndexOrder.inducedList
  have hbase : ((List.finRange e.m).map e.enum).Pairwise
      (fun a b => (e.enum.symm a).val < (e.enum.symm b).val) := by
    rw [List.pairwise_map]
    have hfr : (List.finRange e.m).Pairwise (fun a b : Fin e.m => a.val < b.val) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [hij]
    exact hfr.imp (by intro a b hab; simpa using hab)
  exact hbase.filter (fun x => decide (x ∈ E))

theorem inducedList_eq_map_of_order {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : IndexOrder ι) (D : Finset ι) (τ : Fin D.card ≃ ↥D)
    (hord : ∀ s t : Fin D.card, s < t → e.enum.symm (τ s).1 < e.enum.symm (τ t).1) :
    e.inducedList D = (List.finRange D.card).map (fun s => (τ s).1) := by
  apply list_eq_of_nodup_mem_sorted (k := fun x => (e.enum.symm x).val)
  · intro a b hEq
    exact e.enum.symm.injective (Fin.ext hEq)
  · intro x
    rw [e.mem_inducedList]
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun hx => ⟨τ.symm ⟨x, hx⟩, by simp⟩, fun ⟨s, hs⟩ => hs ▸ (τ s).2⟩
  · exact inducedList_pairwise_lt e D
  · rw [List.pairwise_map]
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hord ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by exact hij)

theorem alongSum_inducedList_H {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) (f : Finset ι → ι → ℝ) :
    alongSum f U.D1 (U.π.inducedList U.H) = ∑ i ∈ U.H, f (U.π.beforeEl i) i := by
  let xs := U.π.inducedList U.H
  have hxs_set : xs.toFinset = U.H := U.π.inducedList_toFinset U.H
  have hxs_nd : xs.Nodup := U.π.inducedList_nodup U.H
  rw [alongSum_eq_sum_get]
  let eFin : Fin xs.length ≃ ↥U.H :=
    Equiv.ofBijective
      (fun k => ⟨xs.get k, by rw [← hxs_set]; exact List.mem_toFinset.mpr (List.get_mem xs k)⟩)
      ⟨fun a b h => (List.nodup_iff_injective_get.mp hxs_nd) (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by
         obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((U.π.mem_inducedList U.H y).mpr hy)
         exact ⟨k, Subtype.ext hk⟩⟩
  rw [← Finset.sum_coe_sort U.H (fun i => f (U.π.beforeEl i) i), ← Equiv.sum_comp eFin]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hset : U.D1 ∪ (xs.take k.1).toFinset = U.π.beforeEl (xs.get k) := by
    have hkH : xs.get k ∈ U.H := by rw [← hxs_set]; exact List.mem_toFinset.mpr (List.get_mem xs k)
    ext y
    rw [Finset.mem_union, List.mem_toFinset, IndexOrder.mem_beforeEl_iff]
    constructor
    · rintro (hyD1 | hyTake)
      · apply U.order_block
        rw [U.blockIdx_of_mem_H hkH]
        rcases Finset.mem_union.mp hyD1 with hX | hD
        · rw [U.blockIdx_of_mem_X hX]; omega
        · rw [U.blockIdx_of_mem_D hD]; omega
      · exact inducedList_take_lt U.π U.H k.2 hyTake
    · intro hlt
      rcases U.mem_five_cases y with hX | hD | hH | hS | hV
      · exact Or.inl (Finset.mem_union_left _ hX)
      · exact Or.inl (Finset.mem_union_right _ hD)
      · exact Or.inr (mem_inducedList_take_of_lt U.π U.H k.2 hH hlt)
      · exfalso
        have hgt : U.π.enum.symm (xs.get k) < U.π.enum.symm y := by
          apply U.order_block
          rw [U.blockIdx_of_mem_H hkH, U.blockIdx_of_mem_S0 hS]; omega
        exact lt_asymm hlt hgt
      · exfalso
        have hgt : U.π.enum.symm (xs.get k) < U.π.enum.symm y := by
          apply U.order_block
          rw [U.blockIdx_of_mem_H hkH, U.blockIdx_of_mem_V hV]; omega
        exact lt_asymm hlt hgt
  rw [hset]
  rfl

theorem alongSum_inducedList_D_of_equiv {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : IndexOrder ι) (D : Finset ι) (τ : Fin D.card ≃ ↥D)
    (hord : ∀ s t : Fin D.card, s < t → e.enum.symm (τ s).1 < e.enum.symm (τ t).1)
    (f : Finset ι → ι → ℝ) :
    alongSum f ∅ (e.inducedList D) = ∑ t : Fin D.card, f (beforeOfEquiv τ t) (τ t).1 := by
  rw [inducedList_eq_map_of_order e D τ hord, alongSum_eq_sum_get]
  let L := (List.finRange D.card).map (fun s => (τ s).1)
  have hlen : L.length = D.card := by simp [L]
  let eIdx : Fin D.card ≃ Fin L.length := Fin.castOrderIso hlen.symm |>.toEquiv
  rw [← Equiv.sum_comp eIdx]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have hget : L.get (eIdx t) = (τ t).1 := by
    simp [L, eIdx, List.get_eq_getElem]
  have htake : (∅ : Finset ι) ∪ (L.take (eIdx t).1).toFinset = beforeOfEquiv τ t := by
    ext y
    simp only [Finset.empty_union, List.mem_toFinset, beforeOfEquiv, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy
      obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hy
      have hj_lt : j < t.1 := by
        have : j < min t.1 L.length := by simpa [eIdx, List.length_take] using hj_len
        omega
      refine ⟨⟨j, lt_trans hj_lt t.2⟩, hj_lt, ?_⟩
      have hgt : L[j]'(by rw [hlen]; exact lt_trans hj_lt t.2) = y := by
        simpa [List.getElem_take] using hj_eq
      simpa [L] using hgt
    · rintro ⟨s, hst, rfl⟩
      rw [List.mem_iff_getElem]
      refine ⟨s.1, by simp only [eIdx, List.length_take, hlen]; exact lt_min hst s.2, ?_⟩
      simp [L, List.getElem_take]
  rw [htake, hget]

/-- Contract 20/25: `telescope26` (`L161` item 7).
Exact two-layer telescoping along segment `B` after initial cancelled set `A`, plus nonnegativity
when every parent in `B` is full (`FullAt`). -/
theorem telescope26 (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n)
    (plan : UpstreamNumericPlan) (n3 : 3 ≤ n)
    (slot : SlotHooks K n ι L (by omega)) (dLift : GridLift K n ι L)
    (U : TRun K n ι L plan n3 slot dLift)
    (α : ArmT) (j : ℕ) (hj : j + 2 ≤ endDeg n α ∧ j % 2 = endDeg n α % 2)
    (A : Finset ι) (B : List ι) (nodup : B.Nodup) (disj : Disjoint A B.toFinset)
    (valid : (U.families α).valid j ∧ (U.families α).valid (j + 2)) :
    let a := U.families α
    let hj2 : j + 2 ≤ n := le_trans hj.1 (U.end_le α)
    let hj0 : j ≤ n := by omega
    let Δk2 : ℝ := (kRank a (A ∪ B.toFinset) (j + 2) hj2 : ℝ) - (kRank a A (j + 2) hj2 : ℝ)
    let Δk0 : ℝ := (kRank a (A ∪ B.toFinset) j hj0 : ℝ) - (kRank a A j hj0 : ℝ)
    let Δc0 : ℝ := (cRank a (A ∪ B.toFinset) j hj0 : ℝ) - (cRank a A j hj0 : ℝ)
    alongSum (fun E i => U.gInc α E i j hj2) A B =
      Δk2 / (Cbin n (j + 2) : ℝ) - Δk0 / (Cbin n j : ℝ) - Δc0 / (Cbin n j : ℝ) ∧
    ((∀ i ∈ B, slot.FullAt (L i)) →
      0 ≤ alongSum (fun E i => U.gInc α E i j hj2) A B) := by
  let a := U.families α
  have hj2 : j + 2 ≤ n := le_trans hj.1 (U.end_le α)
  have hj0 : j ≤ n := by omega
  constructor
  · have hEq :
        alongSum (fun E i => U.gInc α E i j hj2) A B =
          alongSum (fun E i => (bInc a E i (j + 2) hj2 : ℝ) / (Cbin n (j + 2) : ℝ)) A B -
          alongSum (fun E i => (vInc a E i j hj0 : ℝ) / (Cbin n j : ℝ)) A B := by
      unfold TRun.gInc
      exact alongSum_sub _ _ A B
    rw [hEq, alongSum_div, alongSum_div,
      alongSum_telescope_nat (fun E => kRank a E (j + 2) hj2) (fun E i => bInc a E i (j + 2) hj2)
        (fun E i => (increment a E i (j + 2) hj2).2.1) A B,
      alongSum_telescope_nat (fun E => zRank a E j hj0) (fun E i => vInc a E i j hj0)
        (fun E i => (increment a E i j hj0).1) A B]
    have hzAB : (zRank a (A ∪ B.toFinset) j hj0 : ℝ) =
        (kRank a (A ∪ B.toFinset) j hj0 : ℝ) + (cRank a (A ∪ B.toFinset) j hj0 : ℝ) := by
      exact_mod_cast (contact_eq a (A ∪ B.toFinset) j hj0).1.symm
    have hzA : (zRank a A j hj0 : ℝ) =
        (kRank a A j hj0 : ℝ) + (cRank a A j hj0 : ℝ) := by
      exact_mod_cast (contact_eq a A j hj0).1.symm
    rw [hzAB, hzA]
    ring
  · intro hfull
    apply alongSum_nonneg _ A B nodup disj
    intro E x hxB hxnotE
    have hds := slot.FullAt_doubleShadow a E x hxnotE (hfull x hxB) j hj2 valid.1 valid.2
    have hCj_pos : (0 : ℝ) < (Cbin n j : ℝ) := by exact_mod_cast Nat.choose_pos hj0
    have hCj2_pos : (0 : ℝ) < (Cbin n (j + 2) : ℝ) := by exact_mod_cast Nat.choose_pos hj2
    have hdsR : (Cbin n (j + 2) : ℝ) * (vInc a E x j hj0 : ℝ) ≤
        (Cbin n j : ℝ) * (bInc a E x (j + 2) hj2 : ℝ) := by exact_mod_cast hds
    unfold TRun.gInc
    have hdiv : (vInc a E x j hj0 : ℝ) / (Cbin n j : ℝ) ≤
        (bInc a E x (j + 2) hj2 : ℝ) / (Cbin n (j + 2) : ℝ) := by
      rw [div_le_div_iff₀ hCj_pos hCj2_pos]
      linarith
    linarith

/-! ### Contract 21/25: `early27` (`D_early`, `D_start`, and `Ξ(A₁) - σ` budget) -/

/-- Early full-class trace surplus `D_early` computed on `D` alone starting from `∅`. -/
noncomputable def D_early {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) : ℝ :=
  ∑ α : ArmT, ∑ j ∈ (earlySources n α).attach,
    alongSum (fun E i => U.gInc α E i j.1 (U.arm_add2_le α (Finset.mem_filter.mp j.2).1))
      ∅ (U.π.inducedList U.D)

/-- Band-entrance kernel increment `D_start = ∑_α (k_{s_α}^α(A₁) - k_{s_α}^α(D₁)) / C_{s_α}`. -/
noncomputable def D_start {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) : ℝ :=
  ∑ α : ArmT,
    ((kRank (U.families α) U.A1 (headDeg n α) (U.head_le α) : ℝ) -
      (kRank (U.families α) U.D1 (headDeg n α) (U.head_le α) : ℝ)) /
      (Cbin n (headDeg n α) : ℝ)

theorem D_early_nonneg {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) :
    0 ≤ D_early U := by
  unfold D_early
  refine Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun j _ => ?_))
  have hj_arm : j.1 ∈ armSources n α := (Finset.mem_filter.mp j.2).1
  have hj_spec := Finset.mem_filter.mp hj_arm
  have hj_lt : j.1 < endDeg n α := Finset.mem_range.mp hj_spec.1
  have hj_mod : j.1 % 2 = endDeg n α % 2 := hj_spec.2
  have hval2 : (U.families α).valid (j.1 + 2) := by
    cases α with
    | ordArm => change j.1 + 2 ≤ n; exact U.arm_add2_le .ordArm hj_arm
    | tagArm => change 1 ≤ j.1 + 2 ∧ j.1 + 2 ≤ n; exact ⟨by omega, U.arm_add2_le .tagArm hj_arm⟩
  have ht := (telescope26 K n ι L plan n3 slot dLift U α j.1 ⟨by omega, hj_mod⟩
    ∅ (U.π.inducedList U.D) (U.π.inducedList_nodup U.D) (Finset.disjoint_empty_left _)
    ⟨U.arm_valid α hj_arm, hval2⟩).2
  apply ht
  intro i hi
  have hiD : i ∈ U.D := (U.π.mem_inducedList U.D i).mp hi
  exact ((U.mem_D i).mp hiD).2

theorem D_start_nonneg {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) :
    0 ≤ D_start U := by
  unfold D_start
  refine Finset.sum_nonneg (fun α _ => ?_)
  have hmono : kRank (U.families α) U.D1 (headDeg n α) (U.head_le α) ≤
      kRank (U.families α) U.A1 (headDeg n α) (U.head_le α) :=
    (ranks_mono (U.families α) Finset.subset_union_left (headDeg n α) (U.head_le α)).2.1
  have hmonoR : (kRank (U.families α) U.D1 (headDeg n α) (U.head_le α) : ℝ) ≤
      (kRank (U.families α) U.A1 (headDeg n α) (U.head_le α) : ℝ) := by exact_mod_cast hmono
  have hCpos : (0 : ℝ) < (Cbin n (headDeg n α) : ℝ) := by
    exact_mod_cast Nat.choose_pos (U.head_le α)
  exact div_nonneg (by linarith) (le_of_lt hCpos)

theorem TRun.kRank_base_zero {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) (E : Finset ι) :
    kRank (U.families α) E (endDeg n α % 2) (by omega) = 0 := by
  cases α with
  | ordArm =>
    have hmod : endDeg n .ordArm % 2 = 0 ∨ endDeg n .ordArm % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp only [h0]
      exact kRank_ord_deg0_eq_zero K n ι L (by omega) E
    · simp only [h1]
      exact kRank_ord_deg1_eq_zero K n ι L (by omega) E
  | tagArm =>
    have h1 : endDeg n .tagArm % 2 = 1 := Nat.odd_iff.mp U.window.ends.2.1
    simp only [h1]
    exact kRank_marked_deg1_eq_zero K n ι L n3 dLift E

/-- Auxiliary `X`-middle-class budget `P_{t_cut}(X)`. -/
noncomputable def P_tCut {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) : ℝ :=
  ∑ α : ArmT,
    ((kRank (U.families α) U.X (cutDeg n α) (U.cut_le α) : ℝ) / (Cbin n (cutDeg n α) : ℝ) +
     (∑ j ∈ (lateSources n α).attach,
        (cRank (U.families α) U.X j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) /
          (Cbin n j.1 : ℝ)) +
     betaArm n α * (zRank (U.families α) U.X (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ))

/-- Lemma 27 (`eq:cover-27`): potential at `D₁ = X ∪ D`. -/
theorem Xi_D1_bound {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) :
    U.Xi U.D1 ≤
      - ((U.Kend U.X + U.Tloss U.X : ℕ) : ℝ) / (endDim n : ℝ) +
      P_tCut U +
      (∑ α : ArmT,
        betaArm n α * (RRank (U.families α) U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ)) -
      D_early U := by
  have hd_pos : (0 : ℝ) < (endDim n : ℝ) := by exact_mod_cast U.window.mass.1
  have hT_D1 : U.Tloss U.D1 = U.Tloss U.X := by
    unfold TRun.D1
    rw [U.Tloss_union U.disj_XD, U.Tloss_D_eq_zero, add_zero]
  -- Arm-by-arm bound on `∑_{all} c_j^α(D₁)/C_j - k_{ℓ_α}^α(D₁)/d`
  have harm : ∀ α : ArmT,
      (∑ j ∈ (armSources n α).attach,
          (cRank (U.families α) U.D1 j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ)) -
        (kRank (U.families α) U.D1 (endDeg n α) (U.end_le α) : ℝ) / (endDim n : ℝ) ≤
      - (kRank (U.families α) U.X (endDeg n α) (U.end_le α) : ℝ) / (endDim n : ℝ) +
        (kRank (U.families α) U.X (cutDeg n α) (U.cut_le α) : ℝ) / (Cbin n (cutDeg n α) : ℝ) +
        (∑ j ∈ (lateSources n α).attach,
          (cRank (U.families α) U.X j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) /
            (Cbin n j.1 : ℝ)) +
        betaArm n α * (zRank (U.families α) U.X (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ) +
        betaArm n α * (RRank (U.families α) U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ) -
        (∑ j ∈ (earlySources n α).attach,
          alongSum (fun E i => U.gInc α E i j.1 (U.arm_add2_le α (Finset.mem_filter.mp j.2).1))
            ∅ (U.π.inducedList U.D)) := by
    intro α
    set a := U.families α
    have hd_eq : Cbin n (endDeg n α) = endDim n := U.endDim_eq_arm α
    -- Split `armSources n α` into `earlySources n α ⊔ lateSources n α`
    have hsplit_D1 :
        (∑ j ∈ (armSources n α).attach, (cRank a U.D1 j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ)) =
        (∑ j ∈ (earlySources n α).attach,
            (cRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ)) +
        (∑ j ∈ (lateSources n α).attach,
            (cRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ)) := by
      let f : ℕ → ℝ := fun j =>
        if hj : j ≤ n then (cRank a U.D1 j hj : ℝ) / (Cbin n j : ℝ) else 0
      have h1 : (∑ j ∈ (armSources n α).attach, (cRank a U.D1 j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ)) =
          ∑ j ∈ armSources n α, f j := by
        rw [← Finset.sum_attach (armSources n α) f]
        refine Finset.sum_congr rfl (fun j _ => by simp [f, U.arm_le α j.2])
      have h2 : (∑ j ∈ (earlySources n α).attach,
            (cRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ)) =
          ∑ j ∈ earlySources n α, f j := by
        rw [← Finset.sum_attach (earlySources n α) f]
        refine Finset.sum_congr rfl (fun j _ => by simp [f, U.arm_le α (Finset.mem_filter.mp j.2).1])
      have h3 : (∑ j ∈ (lateSources n α).attach,
            (cRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ)) =
          ∑ j ∈ lateSources n α, f j := by
        rw [← Finset.sum_attach (lateSources n α) f]
        refine Finset.sum_congr rfl (fun j _ => by simp [f, U.arm_le α (Finset.mem_filter.mp j.2).1])
      rw [h1, h2, h3, ← Finset.sum_union (earlySources_disj_lateSources n α),
        earlySources_union_lateSources]
    -- Part A: Early range on `D` alone (`A = ∅, B = U.π.inducedList U.D`)
    have nearly_tele :
        (∑ j ∈ (earlySources n α).attach,
          alongSum (fun E i => U.gInc α E i j.1 (U.arm_add2_le α (Finset.mem_filter.mp j.2).1))
            ∅ (U.π.inducedList U.D)) =
        (kRank a U.D (cutDeg n α) (U.cut_le α) : ℝ) / (Cbin n (cutDeg n α) : ℝ) -
        (∑ j ∈ (earlySources n α).attach,
          (cRank a U.D j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ)) := by
      have hterm : ∀ j ∈ (earlySources n α).attach,
          alongSum (fun E i => U.gInc α E i j.1 (U.arm_add2_le α (Finset.mem_filter.mp j.2).1))
            ∅ (U.π.inducedList U.D) =
          ((kRank a U.D (j.1 + 2) (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) : ℝ) /
              (Cbin n (j.1 + 2) : ℝ) -
            (kRank a U.D j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ)) -
          (cRank a U.D j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ) := by
        intro j _
        have hj_arm := (Finset.mem_filter.mp j.2).1
        have hj_spec := Finset.mem_filter.mp hj_arm
        have hj_lt : j.1 < endDeg n α := Finset.mem_range.mp hj_spec.1
        have hval2 : a.valid (j.1 + 2) := by
          cases α with
          | ordArm => change j.1 + 2 ≤ n; exact U.arm_add2_le .ordArm hj_arm
          | tagArm => change 1 ≤ j.1 + 2 ∧ j.1 + 2 ≤ n; exact ⟨by omega, U.arm_add2_le .tagArm hj_arm⟩
        have ht := (telescope26 K n ι L plan n3 slot dLift U α j.1 ⟨by omega, hj_spec.2⟩
          ∅ (U.π.inducedList U.D) (U.π.inducedList_nodup U.D) (Finset.disjoint_empty_left _)
          ⟨U.arm_valid α hj_arm, hval2⟩).1
        have hUD : (∅ : Finset ι) ∪ (U.π.inducedList U.D).toFinset = U.D := by
          rw [Finset.empty_union, U.π.inducedList_toFinset]
        have hk0 : kRank a ∅ (j.1 + 2) (U.arm_add2_le α hj_arm) = 0 := kRank_empty a _ _
        have hk1 : kRank a ∅ j.1 (U.arm_le α hj_arm) = 0 := kRank_empty a _ _
        have hc0 : cRank a ∅ j.1 (U.arm_le α hj_arm) = 0 := by
          have := (contact_eq a ∅ j.1 (U.arm_le α hj_arm)).1
          rw [zRank_empty] at this; omega
        change alongSum (fun E i => U.gInc α E i j.1 (U.arm_add2_le α hj_arm))
            ∅ (U.π.inducedList U.D) =
          ((kRank a (∅ ∪ (U.π.inducedList U.D).toFinset) (j.1 + 2) (U.arm_add2_le α hj_arm) : ℝ) -
            (kRank a ∅ (j.1 + 2) (U.arm_add2_le α hj_arm) : ℝ)) / (Cbin n (j.1 + 2) : ℝ) -
          ((kRank a (∅ ∪ (U.π.inducedList U.D).toFinset) j.1 (U.arm_le α hj_arm) : ℝ) -
            (kRank a ∅ j.1 (U.arm_le α hj_arm) : ℝ)) / (Cbin n j.1 : ℝ) -
          ((cRank a (∅ ∪ (U.π.inducedList U.D).toFinset) j.1 (U.arm_le α hj_arm) : ℝ) -
            (cRank a ∅ j.1 (U.arm_le α hj_arm) : ℝ)) / (Cbin n j.1 : ℝ) at ht
        simp only [hUD, hk0, hk1, hc0, Nat.cast_zero, sub_zero] at ht
        exact ht
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      congr 1
      let fk : ℕ → ℝ := fun m =>
        if hm : m ≤ n then (kRank a U.D m hm : ℝ) / (Cbin n m : ℝ) else 0
      have hsum_k :
          (∑ j ∈ (earlySources n α).attach,
            ((kRank a U.D (j.1 + 2) (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) : ℝ) /
                (Cbin n (j.1 + 2) : ℝ) -
              (kRank a U.D j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ))) =
          ∑ j ∈ earlySources n α, (fk (j + 2) - fk j) := by
        rw [← Finset.sum_attach (earlySources n α) (fun j => fk (j + 2) - fk j)]
        refine Finset.sum_congr rfl (fun j _ => by
          simp [fk, U.arm_add2_le α (Finset.mem_filter.mp j.2).1,
            U.arm_le α (Finset.mem_filter.mp j.2).1])
      rw [hsum_k, earlySources_eq_aligned n U.window α]
      have hcut_ge : endDeg n α % 2 ≤ cutDeg n α := by
        have h1 := U.window.cut.1
        have h2 := (alignUp_le (tCut n) (endDeg n α)).1
        unfold cutDeg; omega
      have hcut_mod : (endDeg n α % 2) % 2 = cutDeg n α % 2 := by
        unfold cutDeg
        rw [Nat.mod_mod, alignUp_mod2]
      rw [sum_aligned_range_telescope (endDeg n α % 2) (cutDeg n α) hcut_ge hcut_mod fk]
      have hbase : fk (endDeg n α % 2) = 0 := by
        have hle0 : endDeg n α % 2 ≤ n := by omega
        simp only [fk, hle0, ↓reduceDIte]
        have hz : kRank a U.D (endDeg n α % 2) hle0 = 0 := U.kRank_base_zero α U.D
        rw [hz]; simp
      rw [hbase, sub_zero]
      simp only [fk, U.cut_le α, ↓reduceDIte]
    -- Part B: Early contact increase from `D` to `D₁ = X ∪ D`
    have hearly_inc :
        (∑ j ∈ (earlySources n α).attach,
          (cRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ)) -
        (∑ j ∈ (earlySources n α).attach,
          (cRank a U.D j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ)) ≤
        betaArm n α * (zRank a U.X (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ) +
        betaArm n α * (RRank a U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      have hCp_pos : (0 : ℝ) < (Cbin n (lastSrc n α) : ℝ) := by
        exact_mod_cast Nat.choose_pos (U.last_le α)
      have hpt : ∀ j ∈ (earlySources n α).attach,
          (cRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ) -
          (cRank a U.D j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ) ≤
          (Cbin n j.1 : ℝ) * ((RRank a U.D (lastSrc n α) (U.last_le α) : ℝ) /
            ((Cbin n (lastSrc n α) : ℝ) ^ 2)) := by
        intro j _
        have hj_arm := (Finset.mem_filter.mp j.2).1
        have hj_le_p : j.1 ≤ lastSrc n α := by
          have h1 := (Finset.mem_filter.mp j.2).2
          have h2 := U.window.cut.2.2.2 α
          have h3 := (U.window.last α).2.2.1
          omega
        have hCj_pos : (0 : ℝ) < (Cbin n j.1 : ℝ) := by
          exact_mod_cast Nat.choose_pos (U.arm_le α hj_arm)
        have hsub : cRank a U.D1 j.1 (U.arm_le α hj_arm) ≤
            cRank a U.D j.1 (U.arm_le α hj_arm) + RRank a U.D j.1 (U.arm_le α hj_arm) :=
          slot.cRank_sub_le_RRank a U.D U.X j.1 (U.arm_le α hj_arm) (U.arm_surjective α hj_arm)
        have hsubR : (cRank a U.D1 j.1 (U.arm_le α hj_arm) : ℝ) -
            (cRank a U.D j.1 (U.arm_le α hj_arm) : ℝ) ≤
            (RRank a U.D j.1 (U.arm_le α hj_arm) : ℝ) := by
          have : (cRank a U.D1 j.1 (U.arm_le α hj_arm) : ℝ) ≤
              (cRank a U.D j.1 (U.arm_le α hj_arm) : ℝ) +
                (RRank a U.D j.1 (U.arm_le α hj_arm) : ℝ) := by exact_mod_cast hsub
          linarith
        have hasc := slot.RRank_ascent a U.D hj_le_p (U.last_le α)
          (U.arm_interval_valid α hj_arm (U.last_le α)) (U.families_contact α)
          (U.arm_surjective α hj_arm) (U.last_surjective α)
        have hmul := mul_le_mul_of_nonneg_left hasc (le_of_lt hCj_pos)
        have hcan : (Cbin n j.1 : ℝ) * ((RRank a U.D j.1 (U.arm_le α hj_arm) : ℝ) /
            ((Cbin n j.1 : ℝ) ^ 2)) =
            (RRank a U.D j.1 (U.arm_le α hj_arm) : ℝ) / (Cbin n j.1 : ℝ) := by
          field_simp [ne_of_gt hCj_pos]
        rw [← sub_div]
        calc ((cRank a U.D1 j.1 (U.arm_le α hj_arm) : ℝ) -
                (cRank a U.D j.1 (U.arm_le α hj_arm) : ℝ)) / (Cbin n j.1 : ℝ)
            ≤ (RRank a U.D j.1 (U.arm_le α hj_arm) : ℝ) / (Cbin n j.1 : ℝ) :=
              div_le_div_of_nonneg_right hsubR (le_of_lt hCj_pos)
          _ = (Cbin n j.1 : ℝ) * ((RRank a U.D j.1 (U.arm_le α hj_arm) : ℝ) /
                ((Cbin n j.1 : ℝ) ^ 2)) := hcan.symm
          _ ≤ (Cbin n j.1 : ℝ) * ((RRank a U.D (lastSrc n α) (U.last_le α) : ℝ) /
                ((Cbin n (lastSrc n α) : ℝ) ^ 2)) := hmul
      have hsum_le :
          (∑ j ∈ (earlySources n α).attach,
            ((cRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ) -
             (cRank a U.D j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ))) ≤
          (∑ j ∈ earlySources n α, (Cbin n j : ℝ)) *
            ((RRank a U.D (lastSrc n α) (U.last_le α) : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2)) := by
        calc _ ≤ ∑ j ∈ (earlySources n α).attach,
                (Cbin n j.1 : ℝ) * ((RRank a U.D (lastSrc n α) (U.last_le α) : ℝ) /
                  ((Cbin n (lastSrc n α) : ℝ) ^ 2)) := Finset.sum_le_sum hpt
          _ = (∑ j ∈ (earlySources n α).attach, (Cbin n j.1 : ℝ)) *
                ((RRank a U.D (lastSrc n α) (U.last_le α) : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2)) :=
              (Finset.sum_mul _ _ _).symm
          _ = (∑ j ∈ earlySources n α, (Cbin n j : ℝ)) *
                ((RRank a U.D (lastSrc n α) (U.last_le α) : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2)) := by
              rw [Finset.sum_attach (earlySources n α) (fun j => (Cbin n j : ℝ))]
      have hRsplit : (RRank a U.D (lastSrc n α) (U.last_le α) : ℝ) ≤
          (RRank a U.D1 (lastSrc n α) (U.last_le α) : ℝ) +
          (zRank a U.X (lastSrc n α) (U.last_le α) : ℝ) := by
        exact_mod_cast slot.RRank_le_add_zRank a U.D U.X (lastSrc n α) (U.last_le α) (U.last_surjective α)
      have hfactor : (∑ j ∈ earlySources n α, (Cbin n j : ℝ)) *
            ((RRank a U.D (lastSrc n α) (U.last_le α) : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2)) =
          betaArm n α * (RRank a U.D (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ) := by
        unfold betaArm
        field_simp [ne_of_gt hd_pos, ne_of_gt hCp_pos]
      have hbeta_nn : 0 ≤ betaArm n α := by
        unfold betaArm
        exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
      calc _ ≤ betaArm n α * (RRank a U.D (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ) := by
              rwa [← hfactor]
        _ ≤ betaArm n α * ((RRank a U.D1 (lastSrc n α) (U.last_le α) : ℝ) +
              (zRank a U.X (lastSrc n α) (U.last_le α) : ℝ)) / (endDim n : ℝ) := by
              gcongr
        _ = betaArm n α * (zRank a U.X (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ) +
            betaArm n α * (RRank a U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ) := by ring
    -- Part C: Late range on `D` after `X` (`A = U.X, B = U.π.inducedList U.D`)
    have hlate_le :
        (∑ j ∈ (lateSources n α).attach,
          (cRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ)) -
        ((kRank a U.D1 (endDeg n α) (U.end_le α) : ℝ) -
          (kRank a U.X (endDeg n α) (U.end_le α) : ℝ)) / (endDim n : ℝ) ≤
        (∑ j ∈ (lateSources n α).attach,
          (cRank a U.X j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ)) -
        ((kRank a U.D1 (cutDeg n α) (U.cut_le α) : ℝ) -
          (kRank a U.X (cutDeg n α) (U.cut_le α) : ℝ)) / (Cbin n (cutDeg n α) : ℝ) := by
      have hterm_nn : ∀ j ∈ (lateSources n α).attach,
          0 ≤
          (((kRank a U.D1 (j.1 + 2) (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
            (kRank a U.X (j.1 + 2) (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
              (Cbin n (j.1 + 2) : ℝ) -
           ((kRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
            (kRank a U.X j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
              (Cbin n j.1 : ℝ)) -
          ((cRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
            (cRank a U.X j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) / (Cbin n j.1 : ℝ) := by
        intro j _
        have hj_arm := (Finset.mem_filter.mp j.2).1
        have hj_spec := Finset.mem_filter.mp hj_arm
        have hj_lt : j.1 < endDeg n α := Finset.mem_range.mp hj_spec.1
        have hval2 : a.valid (j.1 + 2) := by
          cases α with
          | ordArm => change j.1 + 2 ≤ n; exact U.arm_add2_le .ordArm hj_arm
          | tagArm => change 1 ≤ j.1 + 2 ∧ j.1 + 2 ≤ n; exact ⟨by omega, U.arm_add2_le .tagArm hj_arm⟩
        have hdisj_XD : Disjoint U.X (U.π.inducedList U.D).toFinset := by
          rw [U.π.inducedList_toFinset]; exact U.disj_XD
        have ht := telescope26 K n ι L plan n3 slot dLift U α j.1 ⟨by omega, hj_spec.2⟩
          U.X (U.π.inducedList U.D) (U.π.inducedList_nodup U.D) hdisj_XD
          ⟨U.arm_valid α hj_arm, hval2⟩
        have hXD : U.X ∪ (U.π.inducedList U.D).toFinset = U.D1 := by
          rw [U.π.inducedList_toFinset]; rfl
        have hnn : 0 ≤ alongSum (fun E i => U.gInc α E i j.1 (U.arm_add2_le α hj_arm))
            U.X (U.π.inducedList U.D) :=
          ht.2 (fun i hi => ((U.mem_D i).mp ((U.π.mem_inducedList U.D i).mp hi)).2)
        have hEq := ht.1
        change alongSum (fun E i => U.gInc α E i j.1 (U.arm_add2_le α hj_arm))
            U.X (U.π.inducedList U.D) =
          ((kRank a (U.X ∪ (U.π.inducedList U.D).toFinset) (j.1 + 2) (U.arm_add2_le α hj_arm) : ℝ) -
            (kRank a U.X (j.1 + 2) (U.arm_add2_le α hj_arm) : ℝ)) / (Cbin n (j.1 + 2) : ℝ) -
          ((kRank a (U.X ∪ (U.π.inducedList U.D).toFinset) j.1 (U.arm_le α hj_arm) : ℝ) -
            (kRank a U.X j.1 (U.arm_le α hj_arm) : ℝ)) / (Cbin n j.1 : ℝ) -
          ((cRank a (U.X ∪ (U.π.inducedList U.D).toFinset) j.1 (U.arm_le α hj_arm) : ℝ) -
            (cRank a U.X j.1 (U.arm_le α hj_arm) : ℝ)) / (Cbin n j.1 : ℝ) at hEq
        rw [hXD] at hEq
        linarith
      have hsum_nn := Finset.sum_nonneg hterm_nn
      rw [Finset.sum_sub_distrib] at hsum_nn
      let fkD : ℕ → ℝ := fun m =>
        if hm : m ≤ n then
          ((kRank a U.D1 m hm : ℝ) - (kRank a U.X m hm : ℝ)) / (Cbin n m : ℝ)
        else 0
      have htele_late :
          (∑ j ∈ (lateSources n α).attach,
            (((kRank a U.D1 (j.1 + 2) (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
              (kRank a U.X (j.1 + 2) (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
                (Cbin n (j.1 + 2) : ℝ) -
             ((kRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
              (kRank a U.X j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
                (Cbin n j.1 : ℝ))) =
          ((kRank a U.D1 (endDeg n α) (U.end_le α) : ℝ) -
            (kRank a U.X (endDeg n α) (U.end_le α) : ℝ)) / (endDim n : ℝ) -
          ((kRank a U.D1 (cutDeg n α) (U.cut_le α) : ℝ) -
            (kRank a U.X (cutDeg n α) (U.cut_le α) : ℝ)) / (Cbin n (cutDeg n α) : ℝ) := by
        have h1 :
            (∑ j ∈ (lateSources n α).attach,
              (((kRank a U.D1 (j.1 + 2) (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
                (kRank a U.X (j.1 + 2) (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
                  (Cbin n (j.1 + 2) : ℝ) -
               ((kRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
                (kRank a U.X j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
                  (Cbin n j.1 : ℝ))) =
            ∑ j ∈ lateSources n α, (fkD (j + 2) - fkD j) := by
          rw [← Finset.sum_attach (lateSources n α) (fun j => fkD (j + 2) - fkD j)]
          refine Finset.sum_congr rfl (fun j _ => by
            simp [fkD, U.arm_add2_le α (Finset.mem_filter.mp j.2).1,
              U.arm_le α (Finset.mem_filter.mp j.2).1])
        rw [h1, lateSources_eq_aligned n α]
        have hcut_le_end : cutDeg n α ≤ endDeg n α :=
          le_trans (U.window.cut.2.2.2 α) (le_trans (U.window.heads α).2.1 (U.window.heads α).2.2.1)
        rw [sum_aligned_range_telescope (cutDeg n α) (endDeg n α) hcut_le_end (alignUp_mod2 _ _) fkD]
        simp only [fkD, U.end_le α, U.cut_le α, ↓reduceDIte, hd_eq]
      rw [htele_late] at hsum_nn
      have hcsplit :
          (∑ j ∈ (lateSources n α).attach,
            ((cRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
              (cRank a U.X j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) / (Cbin n j.1 : ℝ)) =
          (∑ j ∈ (lateSources n α).attach,
            (cRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ)) -
          (∑ j ∈ (lateSources n α).attach,
            (cRank a U.X j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) / (Cbin n j.1 : ℝ)) := by
        simp_rw [sub_div]
        rw [Finset.sum_sub_distrib]
      rw [hcsplit] at hsum_nn
      linarith
    -- Part D: Cut cancellation `k_{t_α}(D) - k_{t_α}(D₁) ≤ 0`
    have hcut_mono : (kRank a U.D (cutDeg n α) (U.cut_le α) : ℝ) / (Cbin n (cutDeg n α) : ℝ) ≤
        (kRank a U.D1 (cutDeg n α) (U.cut_le α) : ℝ) / (Cbin n (cutDeg n α) : ℝ) := by
      have hm : kRank a U.D (cutDeg n α) (U.cut_le α) ≤ kRank a U.D1 (cutDeg n α) (U.cut_le α) :=
        (ranks_mono a Finset.subset_union_right (cutDeg n α) (U.cut_le α)).2.1
      exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (Nat.cast_nonneg _)
    rw [hsplit_D1]
    have hsub_div1 :
        ((kRank a U.D1 (endDeg n α) (U.end_le α) : ℝ) -
          (kRank a U.X (endDeg n α) (U.end_le α) : ℝ)) / (endDim n : ℝ) =
        (kRank a U.D1 (endDeg n α) (U.end_le α) : ℝ) / (endDim n : ℝ) -
          (kRank a U.X (endDeg n α) (U.end_le α) : ℝ) / (endDim n : ℝ) := sub_div _ _ _
    have hsub_div2 :
        ((kRank a U.D1 (cutDeg n α) (U.cut_le α) : ℝ) -
          (kRank a U.X (cutDeg n α) (U.cut_le α) : ℝ)) / (Cbin n (cutDeg n α) : ℝ) =
        (kRank a U.D1 (cutDeg n α) (U.cut_le α) : ℝ) / (Cbin n (cutDeg n α) : ℝ) -
          (kRank a U.X (cutDeg n α) (U.cut_le α) : ℝ) / (Cbin n (cutDeg n α) : ℝ) := sub_div _ _ _
    rw [hsub_div1, hsub_div2] at hlate_le
    rw [neg_div]
    linarith
  -- Sum over both arms and attach `-Tloss(D₁)/d = -Tloss(X)/d`
  unfold TRun.Xi TRun.Kend P_tCut D_early
  rw [sum_armT, sum_armT, sum_armT, sum_armT, sum_armT, sum_armT, hT_D1]
  have h0 := harm .ordArm
  have h1 := harm .tagArm
  push_cast
  ring_nf at h0 h1 ⊢
  linarith

/-- Middle-class width bound: `P_{t_cut}(X) + c^0_{ℓ₀}(X)/d ≤ 2^(-n/20000) |X|`. -/
theorem P_tCut_bound {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) :
    P_tCut U +
      (cRank (U.families .ordArm) U.X (endDeg n .ordArm) (U.end_le .ordArm) : ℝ) / (endDim n : ℝ) ≤
      (2 : ℝ) ^ (-(n : ℝ) / 20000) * (U.X.card : ℝ) := by
  set a := tCut n
  set w := 562 * n / 1000
  have ha_pos : 1 ≤ a := U.ce.cut.1
  have ha_lt : a < n := U.ce.cut.2.1
  have ha_le : a ≤ n := le_of_lt ha_lt
  have hw_pos : 1 ≤ w := U.ce.cut.2.2.1
  have hratio_lt4 : ((w + a : ℕ) : ℝ) / ((n - a : ℕ) : ℝ) < 4 := U.ce.cut.2.2.2
  have hCa_pos : (0 : ℝ) < (Cbin n a : ℝ) := by exact_mod_cast Nat.choose_pos ha_le
  have hd_pos : (0 : ℝ) < (endDim n : ℝ) := by exact_mod_cast U.window.mass.1
  -- Step 1: For every `i ∈ U.X`, `H_{i, a} ≤ widthBinM n`
  have hH_a : ∀ i ∈ U.X, slot.Htrue i a ≤ widthBinM n := by
    intro i hi
    have hwi : slot.width i ≤ w := ((U.mem_X i).mp hi).2
    have hwb := slot.widthBoundH i a ha_le
    have h1 : slot.Htrue i a ≤ slot.phiDim i a := hwb.1
    have h2 : slot.phiDim i a ≤ (if a = 0 then 1 else if slot.width i = 0 then 0
        else Nat.choose (slot.width i + a - 1) a) := hwb.2.1
    have ha0 : a ≠ 0 := by omega
    simp only [ha0, ↓reduceIte] at h2
    split_ifs at h2 with hw0
    · exact le_trans (le_trans h1 h2) (Nat.zero_le _)
    · refine le_trans (le_trans h1 h2) ?_
      unfold widthBinM
      exact Nat.choose_le_choose a (by omega)
  -- Step 2: For every arm `α`, `c_a^α(X) ≤ |X| * widthBinM n`
  have hc_a_le : ∀ α : ArmT, cRank (U.families α) U.X a ha_le ≤ U.X.card * widthBinM n := by
    intro α
    calc cRank (U.families α) U.X a ha_le
        ≤ zRank (U.families α) U.X a ha_le := SlotHooks.cRank_le_zRank _ _ _ _
      _ ≤ ∑ i ∈ U.X, slot.Htrue i a := slot.zRank_le_sum_Htrue _ _ _ _
      _ ≤ ∑ _i ∈ U.X, widthBinM n := Finset.sum_le_sum (fun i hi => hH_a i hi)
      _ = U.X.card * widthBinM n := by rw [Finset.sum_const, smul_eq_mul]
  -- Step 3: For every arm `α`, `k_{t_α}^α(X) / C_{t_α} ≤ 4 * |X| * widthBinM n / C_a`
  have hk_cut_le : ∀ α : ArmT,
      (kRank (U.families α) U.X (cutDeg n α) (U.cut_le α) : ℝ) / (Cbin n (cutDeg n α) : ℝ) ≤
        4 * (U.X.card : ℝ) * (widthBinM n : ℝ) / (Cbin n a : ℝ) := by
    intro α
    have hal := alignUp_le a (endDeg n α)
    have hcases : cutDeg n α = a ∨ cutDeg n α = a + 1 := by
      change alignUp a (endDeg n α) = a ∨ alignUp a (endDeg n α) = a + 1
      omega
    rcases hcases with heq | heq
    · have hle : kRank (U.families α) U.X (cutDeg n α) (U.cut_le α) ≤ U.X.card * widthBinM n := by
        calc kRank (U.families α) U.X (cutDeg n α) (U.cut_le α)
            ≤ zRank (U.families α) U.X (cutDeg n α) (U.cut_le α) := SlotHooks.kRank_le_zRank _ _ _ _
          _ ≤ ∑ i ∈ U.X, slot.Htrue i (cutDeg n α) := slot.zRank_le_sum_Htrue _ _ _ _
          _ = ∑ i ∈ U.X, slot.Htrue i a := by simp only [heq]
          _ ≤ ∑ _i ∈ U.X, widthBinM n := Finset.sum_le_sum (fun i hi => hH_a i hi)
          _ = U.X.card * widthBinM n := by rw [Finset.sum_const, smul_eq_mul]
      have hleR : (kRank (U.families α) U.X (cutDeg n α) (U.cut_le α) : ℝ) ≤
          (U.X.card : ℝ) * (widthBinM n : ℝ) := by exact_mod_cast hle
      rw [show Cbin n (cutDeg n α) = Cbin n a by rw [heq]]
      have h1 : (kRank (U.families α) U.X (cutDeg n α) (U.cut_le α) : ℝ) / (Cbin n a : ℝ) ≤
          (U.X.card : ℝ) * (widthBinM n : ℝ) / (Cbin n a : ℝ) :=
        div_le_div_of_nonneg_right hleR (le_of_lt hCa_pos)
      have hnn : 0 ≤ (U.X.card : ℝ) * (widthBinM n : ℝ) / (Cbin n a : ℝ) := by positivity
      have h4 : 4 * (U.X.card : ℝ) * (widthBinM n : ℝ) / (Cbin n a : ℝ) =
          4 * ((U.X.card : ℝ) * (widthBinM n : ℝ) / (Cbin n a : ℝ)) := by ring
      linarith
    · have ha1_le : a + 1 ≤ n := by rw [← heq]; exact U.cut_le α
      have hH_a1 : ∀ i ∈ U.X, slot.Htrue i (a + 1) ≤ Nat.choose (w + a) (a + 1) := by
        intro i hi
        have hwi : slot.width i ≤ w := ((U.mem_X i).mp hi).2
        have hwb := slot.widthBoundH i (a + 1) ha1_le
        have h1 : slot.Htrue i (a + 1) ≤ slot.phiDim i (a + 1) := hwb.1
        have h2 : slot.phiDim i (a + 1) ≤ (if a + 1 = 0 then 1 else if slot.width i = 0 then 0
            else Nat.choose (slot.width i + (a + 1) - 1) (a + 1)) := hwb.2.1
        have ha10 : a + 1 ≠ 0 := by omega
        simp only [ha10, ↓reduceIte] at h2
        split_ifs at h2 with hw0
        · exact le_trans (le_trans h1 h2) (Nat.zero_le _)
        · exact le_trans (le_trans h1 h2) (Nat.choose_le_choose (a + 1) (by omega))
      have hk_le : kRank (U.families α) U.X (cutDeg n α) (U.cut_le α) ≤
          U.X.card * Nat.choose (w + a) (a + 1) := by
        calc kRank (U.families α) U.X (cutDeg n α) (U.cut_le α)
            ≤ zRank (U.families α) U.X (cutDeg n α) (U.cut_le α) := SlotHooks.kRank_le_zRank _ _ _ _
          _ ≤ ∑ i ∈ U.X, slot.Htrue i (cutDeg n α) := slot.zRank_le_sum_Htrue _ _ _ _
          _ = ∑ i ∈ U.X, slot.Htrue i (a + 1) := by simp only [heq]
          _ ≤ ∑ _i ∈ U.X, Nat.choose (w + a) (a + 1) := Finset.sum_le_sum (fun i hi => hH_a1 i hi)
          _ = U.X.card * Nat.choose (w + a) (a + 1) := by rw [Finset.sum_const, smul_eq_mul]
      -- Ratio identity: `choose(w+a, a+1) / C_{a+1} = ((w+a)/(n-a)) * (widthBinM n / C_a)`
      have hnum : Nat.choose (w + a - 1) a * (w + a) = Nat.choose (w + a) (a + 1) * (a + 1) :=
        nat_choose_step_both (w + a) (a + 1) (by omega) (by omega)
      have hden : Cbin n a * (n - a) = Cbin n (a + 1) * (a + 1) := by
        unfold Cbin; exact (Nat.choose_succ_right_eq n a).symm
      have hCa1_pos : (0 : ℝ) < (Cbin n (a + 1) : ℝ) := by exact_mod_cast Nat.choose_pos ha1_le
      have hna_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - a by omega)
      have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
      have hnumR : (widthBinM n : ℝ) * ((w + a : ℕ) : ℝ) =
          (Nat.choose (w + a) (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) := by
        unfold widthBinM; exact_mod_cast hnum
      have hdenR : (Cbin n a : ℝ) * ((n - a : ℕ) : ℝ) =
          (Cbin n (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) := by exact_mod_cast hden
      have hratio_eq : (Nat.choose (w + a) (a + 1) : ℝ) / (Cbin n (a + 1) : ℝ) =
          (((w + a : ℕ) : ℝ) / ((n - a : ℕ) : ℝ)) * ((widthBinM n : ℝ) / (Cbin n a : ℝ)) := by
        rw [div_mul_div_comm, div_eq_div_iff (ne_of_gt hCa1_pos) (by positivity)]
        have hmul : ((Nat.choose (w + a) (a + 1) : ℝ) * (((n - a : ℕ) : ℝ) * (Cbin n a : ℝ))) *
            ((a + 1 : ℕ) : ℝ) =
            ((((w + a : ℕ) : ℝ) * (widthBinM n : ℝ)) * (Cbin n (a + 1) : ℝ)) *
            ((a + 1 : ℕ) : ℝ) := by
          calc ((Nat.choose (w + a) (a + 1) : ℝ) * (((n - a : ℕ) : ℝ) * (Cbin n a : ℝ))) *
                  ((a + 1 : ℕ) : ℝ)
              = ((Nat.choose (w + a) (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ)) *
                  ((Cbin n a : ℝ) * ((n - a : ℕ) : ℝ)) := by ring
            _ = ((widthBinM n : ℝ) * ((w + a : ℕ) : ℝ)) *
                  ((Cbin n (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ)) := by rw [← hnumR, hdenR]
            _ = ((((w + a : ℕ) : ℝ) * (widthBinM n : ℝ)) * (Cbin n (a + 1) : ℝ)) *
                  ((a + 1 : ℕ) : ℝ) := by ring
        exact mul_right_cancel₀ (ne_of_gt ha1_pos) hmul
      have hle_ratio : (Nat.choose (w + a) (a + 1) : ℝ) / (Cbin n (a + 1) : ℝ) ≤
          4 * ((widthBinM n : ℝ) / (Cbin n a : ℝ)) := by
        rw [hratio_eq]
        exact mul_le_mul_of_nonneg_right (le_of_lt hratio_lt4) (by positivity)
      rw [show Cbin n (cutDeg n α) = Cbin n (a + 1) by rw [heq]]
      have hk_leR : (kRank (U.families α) U.X (cutDeg n α) (U.cut_le α) : ℝ) ≤
          (U.X.card : ℝ) * (Nat.choose (w + a) (a + 1) : ℝ) := by exact_mod_cast hk_le
      calc (kRank (U.families α) U.X (cutDeg n α) (U.cut_le α) : ℝ) / (Cbin n (a + 1) : ℝ)
          ≤ ((U.X.card : ℝ) * (Nat.choose (w + a) (a + 1) : ℝ)) / (Cbin n (a + 1) : ℝ) :=
            div_le_div_of_nonneg_right hk_leR (le_of_lt hCa1_pos)
        _ = (U.X.card : ℝ) * ((Nat.choose (w + a) (a + 1) : ℝ) / (Cbin n (a + 1) : ℝ)) := by ring
        _ ≤ (U.X.card : ℝ) * (4 * ((widthBinM n : ℝ) / (Cbin n a : ℝ))) :=
            mul_le_mul_of_nonneg_left hle_ratio (Nat.cast_nonneg _)
        _ = 4 * (U.X.card : ℝ) * (widthBinM n : ℝ) / (Cbin n a : ℝ) := by ring
  -- Step 4: Descent for any `j ∈ [a, n]` on either arm
  have hc_desc_X : ∀ (α : ArmT) (j : ℕ) (hja : a ≤ j) (hjn : j ≤ n),
      (cRank (U.families α) U.X j hjn : ℝ) / (Cbin n j : ℝ) ≤
        (Cbin n j : ℝ) * ((U.X.card : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by
    intro α j hja hjn
    have hval : ∀ m, a ≤ m → m ≤ j → (U.families α).valid m := by
      intro m hm1 hm2
      cases α
      · change m ≤ n; omega
      · change 1 ≤ m ∧ m ≤ n; omega
    have hdesc := slot.cRank_descent (U.families α) U.X hja hjn hval (U.families_contact α)
    have hCj_pos : (0 : ℝ) < (Cbin n j : ℝ) := by exact_mod_cast Nat.choose_pos hjn
    have hc_aR : (cRank (U.families α) U.X a ha_le : ℝ) ≤ (U.X.card : ℝ) * (widthBinM n : ℝ) := by
      exact_mod_cast hc_a_le α
    have hstep1 : (cRank (U.families α) U.X j hjn : ℝ) / ((Cbin n j : ℝ) ^ 2) ≤
        (U.X.card : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2) :=
      le_trans hdesc (div_le_div_of_nonneg_right hc_aR (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hCj_pos)
    have hcan : (Cbin n j : ℝ) * ((cRank (U.families α) U.X j hjn : ℝ) / ((Cbin n j : ℝ) ^ 2)) =
        (cRank (U.families α) U.X j hjn : ℝ) / (Cbin n j : ℝ) := by
      field_simp [ne_of_gt hCj_pos]
    linarith
  -- Step 5: Sum of late contacts + `c^0_{ℓ₀}(X)/d`
  have hlate_sum :
      (∑ α : ArmT, ∑ j ∈ (lateSources n α).attach,
        (cRank (U.families α) U.X j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) /
          (Cbin n j.1 : ℝ)) +
      (cRank (U.families .ordArm) U.X (endDeg n .ordArm) (U.end_le .ordArm) : ℝ) / (endDim n : ℝ) ≤
      (U.X.card : ℝ) * (((G n + endDim n : ℕ) : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by
    have harm_late : ∀ α : ArmT,
        (∑ j ∈ (lateSources n α).attach,
          (cRank (U.families α) U.X j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) /
            (Cbin n j.1 : ℝ)) ≤
        (∑ j ∈ armSources n α, (Cbin n j : ℝ)) *
          ((U.X.card : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by
      intro α
      have h1 :
          (∑ j ∈ (lateSources n α).attach,
            (cRank (U.families α) U.X j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) /
              (Cbin n j.1 : ℝ)) ≤
          ∑ j ∈ (lateSources n α).attach,
            (Cbin n j.1 : ℝ) * ((U.X.card : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hj_ge_cut : cutDeg n α ≤ j.1 := (Finset.mem_filter.mp j.2).2
        have ha_le_cut : a ≤ cutDeg n α := (alignUp_le a (endDeg n α)).1
        exact hc_desc_X α j.1 (le_trans ha_le_cut hj_ge_cut) (U.arm_le α (Finset.mem_filter.mp j.2).1)
      calc _ ≤ (∑ j ∈ (lateSources n α).attach, (Cbin n j.1 : ℝ)) *
              ((U.X.card : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by
            rwa [← Finset.sum_mul] at h1
        _ = (∑ j ∈ lateSources n α, (Cbin n j : ℝ)) *
              ((U.X.card : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by
            rw [Finset.sum_attach (lateSources n α) (fun j => (Cbin n j : ℝ))]
        _ ≤ (∑ j ∈ armSources n α, (Cbin n j : ℝ)) *
              ((U.X.card : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.cast_nonneg _)
    have hend_X :
        (cRank (U.families .ordArm) U.X (endDeg n .ordArm) (U.end_le .ordArm) : ℝ) / (endDim n : ℝ) ≤
        (endDim n : ℝ) * ((U.X.card : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by
      have ha_le_end : a ≤ endDeg n .ordArm :=
        le_trans U.window.cut.2.1 (le_trans (U.window.cut.2.2.2 .ordArm)
          (le_trans (U.window.heads .ordArm).2.1 (U.window.heads .ordArm).2.2.1))
      exact hc_desc_X .ordArm (endDeg n .ordArm) ha_le_end (U.end_le .ordArm)
    have hmass : (∑ α : ArmT, ∑ j ∈ armSources n α, (Cbin n j : ℝ)) + (endDim n : ℝ) = (G n : ℝ) := by
      exact_mod_cast U.window.mass.2.2
    have hG_le : (G n : ℝ) ≤ ((G n + endDim n : ℕ) : ℝ) := by push_cast; linarith
    have h0 := harm_late .ordArm
    have h1 := harm_late .tagArm
    rw [sum_armT] at hmass ⊢
    have hsum_comb :
        (∑ j ∈ (lateSources n .ordArm).attach,
          (cRank (U.families .ordArm) U.X j.1 (U.arm_le .ordArm (Finset.mem_filter.mp j.2).1) : ℝ) /
            (Cbin n j.1 : ℝ)) +
        (∑ j ∈ (lateSources n .tagArm).attach,
          (cRank (U.families .tagArm) U.X j.1 (U.arm_le .tagArm (Finset.mem_filter.mp j.2).1) : ℝ) /
            (Cbin n j.1 : ℝ)) +
        (cRank (U.families .ordArm) U.X (endDeg n .ordArm) (U.end_le .ordArm) : ℝ) / (endDim n : ℝ) ≤
        (G n : ℝ) * ((U.X.card : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by
      have hadd := add_le_add (add_le_add h0 h1) hend_X
      calc _ ≤ ((∑ j ∈ armSources n .ordArm, (Cbin n j : ℝ)) +
                (∑ j ∈ armSources n .tagArm, (Cbin n j : ℝ)) + (endDim n : ℝ)) *
                ((U.X.card : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by linarith
        _ = (G n : ℝ) * ((U.X.card : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by rw [hmass]
    calc _ ≤ (G n : ℝ) * ((U.X.card : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) := hsum_comb
      _ ≤ ((G n + endDim n : ℕ) : ℝ) *
            ((U.X.card : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hG_le (by positivity)
      _ = (U.X.card : ℝ) *
            (((G n + endDim n : ℕ) : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by ring
  -- Step 6: `z_{p_α}^α(X) / d ≤ |X|` via `BoardScale.mass` (`C_{p_α} ≤ C_{ℓ_α} = d`)
  have hz_p_le : ∀ α : ArmT,
      betaArm n α * (zRank (U.families α) U.X (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ) ≤
        max (betaArm n .ordArm) (betaArm n .tagArm) * (U.X.card : ℝ) := by
    intro α
    have hbeta_nn : 0 ≤ betaArm n α := by
      unfold betaArm
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
    have hbeta_le : betaArm n α ≤ max (betaArm n .ordArm) (betaArm n .tagArm) := by
      cases α
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hz_nat : zRank (U.families α) U.X (lastSrc n α) (U.last_le α) ≤ U.X.card * endDim n := by
      have hCp_le : Cbin n (lastSrc n α) ≤ endDim n := by
        rw [← U.endDim_eq_arm α]
        exact (U.boards.each α).mass.2
      calc zRank (U.families α) U.X (lastSrc n α) (U.last_le α)
          ≤ ∑ i ∈ U.X, slot.Htrue i (lastSrc n α) := slot.zRank_le_sum_Htrue _ _ _ _
        _ ≤ ∑ _i ∈ U.X, Cbin n (lastSrc n α) :=
            Finset.sum_le_sum (fun i _ => slot.Htrue_le_Cbin i (lastSrc n α) (U.last_le α))
        _ = U.X.card * Cbin n (lastSrc n α) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ U.X.card * endDim n := Nat.mul_le_mul_left _ hCp_le
    have hz_div : (zRank (U.families α) U.X (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ) ≤
        (U.X.card : ℝ) := by
      rw [div_le_iff₀ hd_pos]
      exact_mod_cast hz_nat
    calc betaArm n α * (zRank (U.families α) U.X (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ)
        = betaArm n α * ((zRank (U.families α) U.X (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ)) := by ring
      _ ≤ betaArm n α * (U.X.card : ℝ) := mul_le_mul_of_nonneg_left hz_div hbeta_nn
      _ ≤ max (betaArm n .ordArm) (betaArm n .tagArm) * (U.X.card : ℝ) :=
          mul_le_mul_of_nonneg_right hbeta_le (Nat.cast_nonneg _)
  -- Step 7: Combine all three pieces and apply `U.ce.middle`
  have hmid := U.ce.middle
  have hmid_mul := mul_le_mul_of_nonneg_right hmid (Nat.cast_nonneg U.X.card)
  unfold P_tCut
  rw [sum_armT]
  rw [sum_armT] at hlate_sum
  have hk0 := hk_cut_le .ordArm
  have hk1 := hk_cut_le .tagArm
  have hz0 := hz_p_le .ordArm
  have hz1 := hz_p_le .tagArm
  ring_nf at hk0 hk1 hz0 hz1 hlate_sum hmid_mul ⊢
  linarith

/-- Contract 21/25: `early27`. Combines `Xi_D1_bound`, `P_tCut_bound`, `H`-band telescoping,
off-band descent, `cross23_24`, and `gaps25` into the `Ξ(A₁) - σ` budget. -/
theorem early27 (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n)
    (plan : UpstreamNumericPlan) (n3 : 3 ≤ n)
    (slot : SlotHooks K n ι L (by omega)) (dLift : GridLift K n ι L)
    (hooks : GrowthAndMarkHooks K n ι L (by omega) plan slot)
    (U : TRun K n ι L plan n3 slot dLift) :
    D_early U =
      (∑ α : ArmT, ∑ j ∈ (earlySources n α).attach,
        alongSum (fun E i => U.gInc α E i j.1 (U.arm_add2_le α (Finset.mem_filter.mp j.2).1))
          ∅ (U.π.inducedList U.D)) ∧
    0 ≤ D_early U ∧
    D_start U =
      (∑ α : ArmT,
        ((kRank (U.families α) U.A1 (headDeg n α) (U.head_le α) : ℝ) -
          (kRank (U.families α) U.D1 (headDeg n α) (U.head_le α) : ℝ)) /
          (Cbin n (headDeg n α) : ℝ)) ∧
    0 ≤ D_start U ∧
    U.Xi U.A1 - U.sigma ≤
      - (1 - (2 : ℝ) ^ (-(n : ℝ) / 20000)) * (U.X.card : ℝ) -
      D_early U - D_start U - U.E_tr / 2 +
      etaCost n * (∑ α : ArmT, (U.qArm α : ℝ) / (endDim n : ℝ)) := by
  refine ⟨rfl, D_early_nonneg U, rfl, D_start_nonneg U, ?_⟩
  have hd_pos : (0 : ℝ) < (endDim n : ℝ) := by exact_mod_cast U.window.mass.1
  have hdisj_D1H : Disjoint U.D1 U.H := by
    unfold TRun.D1
    rw [Finset.disjoint_union_left]
    exact ⟨U.disj_XH, U.disj_DH⟩
  -- Step 1: Exact `H`-band contribution `-E_tr - D_start` and off-band bound
  have hH_band_sum :
      (∑ α : ArmT, ∑ j ∈ (bandSources n α).attach,
        ((cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
         (cRank (U.families α) U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
          (Cbin n j.1 : ℝ)) -
      ((U.Kend U.A1 : ℝ) - (U.Kend U.D1 : ℝ) + (U.Tloss U.H : ℝ)) / (endDim n : ℝ) =
      - U.E_tr - D_start U := by
    have harm_band : ∀ α : ArmT,
        (∑ j ∈ (bandSources n α).attach,
          ((cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
           (cRank (U.families α) U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
            (Cbin n j.1 : ℝ)) -
        ((kRank (U.families α) U.A1 (endDeg n α) (U.end_le α) : ℝ) -
         (kRank (U.families α) U.D1 (endDeg n α) (U.end_le α) : ℝ)) / (endDim n : ℝ) =
        - (∑ i ∈ U.H, ∑ j ∈ (bandSources n α).attach,
            U.gInc α (U.π.beforeEl i) i j.1 (U.arm_add2_le α (Finset.mem_filter.mp j.2).1)) -
        ((kRank (U.families α) U.A1 (headDeg n α) (U.head_le α) : ℝ) -
         (kRank (U.families α) U.D1 (headDeg n α) (U.head_le α) : ℝ)) /
          (Cbin n (headDeg n α) : ℝ) := by
      intro α
      let a := U.families α
      have hd_eq : Cbin n (endDeg n α) = endDim n := U.endDim_eq_arm α
      have hswap :
          (∑ i ∈ U.H, ∑ j ∈ (bandSources n α).attach,
            U.gInc α (U.π.beforeEl i) i j.1 (U.arm_add2_le α (Finset.mem_filter.mp j.2).1)) =
          ∑ j ∈ (bandSources n α).attach,
            alongSum (fun E i => U.gInc α E i j.1 (U.arm_add2_le α (Finset.mem_filter.mp j.2).1))
              U.D1 (U.π.inducedList U.H) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        exact (alongSum_inducedList_H U (fun E i =>
          U.gInc α E i j.1 (U.arm_add2_le α (Finset.mem_filter.mp j.2).1))).symm
      rw [hswap]
      have htele_pt : ∀ j ∈ (bandSources n α).attach,
          alongSum (fun E i => U.gInc α E i j.1 (U.arm_add2_le α (Finset.mem_filter.mp j.2).1))
            U.D1 (U.π.inducedList U.H) =
          (((kRank a U.A1 (j.1 + 2) (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
            (kRank a U.D1 (j.1 + 2) (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
              (Cbin n (j.1 + 2) : ℝ) -
           ((kRank a U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
            (kRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
              (Cbin n j.1 : ℝ)) -
          ((cRank a U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
           (cRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) / (Cbin n j.1 : ℝ) := by
        intro j _
        have hj_arm := (Finset.mem_filter.mp j.2).1
        have hj_spec := Finset.mem_filter.mp hj_arm
        have hj_lt : j.1 < endDeg n α := Finset.mem_range.mp hj_spec.1
        have hval2 : a.valid (j.1 + 2) := by
          cases α with
          | ordArm => change j.1 + 2 ≤ n; exact U.arm_add2_le .ordArm hj_arm
          | tagArm => change 1 ≤ j.1 + 2 ∧ j.1 + 2 ≤ n; exact ⟨by omega, U.arm_add2_le .tagArm hj_arm⟩
        have ht := (telescope26 K n ι L plan n3 slot dLift U α j.1 ⟨by omega, hj_spec.2⟩
          U.D1 (U.π.inducedList U.H) (U.π.inducedList_nodup U.H)
          (by rw [U.π.inducedList_toFinset]; exact hdisj_D1H)
          ⟨U.arm_valid α hj_arm, hval2⟩).1
        have hUA1 : U.D1 ∪ (U.π.inducedList U.H).toFinset = U.A1 := by
          rw [U.π.inducedList_toFinset]; rfl
        change alongSum (fun E i => U.gInc α E i j.1 (U.arm_add2_le α hj_arm))
            U.D1 (U.π.inducedList U.H) =
          ((kRank a (U.D1 ∪ (U.π.inducedList U.H).toFinset) (j.1 + 2) (U.arm_add2_le α hj_arm) : ℝ) -
            (kRank a U.D1 (j.1 + 2) (U.arm_add2_le α hj_arm) : ℝ)) / (Cbin n (j.1 + 2) : ℝ) -
          ((kRank a (U.D1 ∪ (U.π.inducedList U.H).toFinset) j.1 (U.arm_le α hj_arm) : ℝ) -
            (kRank a U.D1 j.1 (U.arm_le α hj_arm) : ℝ)) / (Cbin n j.1 : ℝ) -
          ((cRank a (U.D1 ∪ (U.π.inducedList U.H).toFinset) j.1 (U.arm_le α hj_arm) : ℝ) -
            (cRank a U.D1 j.1 (U.arm_le α hj_arm) : ℝ)) / (Cbin n j.1 : ℝ) at ht
        rw [hUA1] at ht
        exact ht
      rw [Finset.sum_congr rfl htele_pt, Finset.sum_sub_distrib]
      let fkH : ℕ → ℝ := fun m =>
        if hm : m ≤ n then
          ((kRank a U.A1 m hm : ℝ) - (kRank a U.D1 m hm : ℝ)) / (Cbin n m : ℝ)
        else 0
      have hband_k :
          (∑ j ∈ (bandSources n α).attach,
            (((kRank a U.A1 (j.1 + 2) (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
              (kRank a U.D1 (j.1 + 2) (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
                (Cbin n (j.1 + 2) : ℝ) -
             ((kRank a U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
              (kRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
                (Cbin n j.1 : ℝ))) =
          ((kRank a U.A1 (endDeg n α) (U.end_le α) : ℝ) -
           (kRank a U.D1 (endDeg n α) (U.end_le α) : ℝ)) / (endDim n : ℝ) -
          ((kRank a U.A1 (headDeg n α) (U.head_le α) : ℝ) -
           (kRank a U.D1 (headDeg n α) (U.head_le α) : ℝ)) / (Cbin n (headDeg n α) : ℝ) := by
        have h1 :
            (∑ j ∈ (bandSources n α).attach,
              (((kRank a U.A1 (j.1 + 2) (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
                (kRank a U.D1 (j.1 + 2) (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
                  (Cbin n (j.1 + 2) : ℝ) -
               ((kRank a U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
                (kRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
                  (Cbin n j.1 : ℝ))) =
            ∑ j ∈ bandSources n α, (fkH (j + 2) - fkH j) := by
          rw [← Finset.sum_attach (bandSources n α) (fun j => fkH (j + 2) - fkH j)]
          refine Finset.sum_congr rfl (fun j _ => by
            simp [fkH, U.arm_add2_le α (Finset.mem_filter.mp j.2).1,
              U.arm_le α (Finset.mem_filter.mp j.2).1])
        rw [h1, sum_bandSources_telescope n U.window α fkH]
        simp only [fkH, U.end_le α, U.head_le α, ↓reduceDIte, hd_eq]
      rw [hband_k]
      ring
    have hT_H : (U.Tloss U.H : ℝ) / (endDim n : ℝ) =
        ∑ i ∈ U.H, (1 - (slot.Htrue i (endDeg n .ordArm) : ℝ) / (endDim n : ℝ)) := by
      have hnat : U.Tloss U.H + U.Hsum U.H = endDim n * U.H.card :=
        Nat.sub_add_cancel (U.Hsum_le_mul U.H)
      have hR : (U.Tloss U.H : ℝ) = (endDim n : ℝ) * (U.H.card : ℝ) - (U.Hsum U.H : ℝ) := by
        have : (U.Tloss U.H : ℝ) + (U.Hsum U.H : ℝ) = (endDim n : ℝ) * (U.H.card : ℝ) := by
          exact_mod_cast hnat
        linarith
      rw [hR, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hd_pos)]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      unfold TRun.Hsum
      rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      simp_rw [← div_eq_mul_inv]
    have hE_eq : U.E_tr =
        (U.Tloss U.H : ℝ) / (endDim n : ℝ) +
        (∑ i ∈ U.H, ∑ j ∈ (bandSources n .ordArm).attach,
          U.gInc .ordArm (U.π.beforeEl i) i j.1 (U.arm_add2_le .ordArm (Finset.mem_filter.mp j.2).1)) +
        (∑ i ∈ U.H, ∑ j ∈ (bandSources n .tagArm).attach,
          U.gInc .tagArm (U.π.beforeEl i) i j.1 (U.arm_add2_le .tagArm (Finset.mem_filter.mp j.2).1)) := by
      unfold TRun.E_tr TRun.P_tr
      rw [Finset.sum_add_distrib, ← hT_H]
      simp_rw [sum_armT]
      rw [Finset.sum_add_distrib, add_assoc]
    have h0 := harm_band .ordArm
    have h1 := harm_band .tagArm
    unfold TRun.Kend D_start
    rw [sum_armT, sum_armT, sum_armT, sum_armT]
    push_cast
    rw [hE_eq]
    have hdiv_add :
        (((kRank (U.families .ordArm) U.A1 (endDeg n .ordArm) (U.end_le .ordArm) : ℝ) +
          (kRank (U.families .tagArm) U.A1 (endDeg n .tagArm) (U.end_le .tagArm) : ℝ)) -
         ((kRank (U.families .ordArm) U.D1 (endDeg n .ordArm) (U.end_le .ordArm) : ℝ) +
          (kRank (U.families .tagArm) U.D1 (endDeg n .tagArm) (U.end_le .tagArm) : ℝ)) +
          (U.Tloss U.H : ℝ)) / (endDim n : ℝ) =
        ((kRank (U.families .ordArm) U.A1 (endDeg n .ordArm) (U.end_le .ordArm) : ℝ) -
          (kRank (U.families .ordArm) U.D1 (endDeg n .ordArm) (U.end_le .ordArm) : ℝ)) / (endDim n : ℝ) +
        ((kRank (U.families .tagArm) U.A1 (endDeg n .tagArm) (U.end_le .tagArm) : ℝ) -
          (kRank (U.families .tagArm) U.D1 (endDeg n .tagArm) (U.end_le .tagArm) : ℝ)) / (endDim n : ℝ) +
        (U.Tloss U.H : ℝ) / (endDim n : ℝ) := by ring
    linarith
  -- Step 2: Off-band contact increment from `D₁` to `A₁ = D₁ ∪ H`
  have hoff_band : ∀ α : ArmT,
      (∑ j ∈ (offBandSources n α).attach,
        ((cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
         (cRank (U.families α) U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
          (Cbin n j.1 : ℝ)) ≤
      8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ)) *
        (RRank (U.families α) U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ) := by
    intro α
    let a := U.families α
    have hCp_pos : (0 : ℝ) < (Cbin n (lastSrc n α) : ℝ) := by
      exact_mod_cast Nat.choose_pos (U.last_le α)
    have hpt : ∀ j ∈ (offBandSources n α).attach,
        ((cRank a U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
         (cRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) / (Cbin n j.1 : ℝ) ≤
        (Cbin n j.1 : ℝ) * ((RRank a U.D1 (lastSrc n α) (U.last_le α) : ℝ) /
          ((Cbin n (lastSrc n α) : ℝ) ^ 2)) := by
      intro j _
      have hj_arm := (Finset.mem_filter.mp j.2).1
      have hj_le_p : j.1 ≤ lastSrc n α := by
        have h1 := (Finset.mem_filter.mp j.2).2
        have h2 := (U.window.last α).2.2.1
        omega
      have hCj_pos : (0 : ℝ) < (Cbin n j.1 : ℝ) := by
        exact_mod_cast Nat.choose_pos (U.arm_le α hj_arm)
      have hA1_comm : U.A1 = U.H ∪ U.D1 := Finset.union_comm U.D1 U.H
      have hsub : cRank a U.A1 j.1 (U.arm_le α hj_arm) ≤
          cRank a U.D1 j.1 (U.arm_le α hj_arm) + RRank a U.D1 j.1 (U.arm_le α hj_arm) := by
        rw [hA1_comm]
        exact slot.cRank_sub_le_RRank a U.D1 U.H j.1 (U.arm_le α hj_arm) (U.arm_surjective α hj_arm)
      have hsubR : (cRank a U.A1 j.1 (U.arm_le α hj_arm) : ℝ) -
          (cRank a U.D1 j.1 (U.arm_le α hj_arm) : ℝ) ≤
          (RRank a U.D1 j.1 (U.arm_le α hj_arm) : ℝ) := by
        have : (cRank a U.A1 j.1 (U.arm_le α hj_arm) : ℝ) ≤
            (cRank a U.D1 j.1 (U.arm_le α hj_arm) : ℝ) +
              (RRank a U.D1 j.1 (U.arm_le α hj_arm) : ℝ) := by exact_mod_cast hsub
        linarith
      have hasc := slot.RRank_ascent a U.D1 hj_le_p (U.last_le α)
        (U.arm_interval_valid α hj_arm (U.last_le α)) (U.families_contact α)
        (U.arm_surjective α hj_arm) (U.last_surjective α)
      have hmul := mul_le_mul_of_nonneg_left hasc (le_of_lt hCj_pos)
      have hcan : (Cbin n j.1 : ℝ) * ((RRank a U.D1 j.1 (U.arm_le α hj_arm) : ℝ) /
          ((Cbin n j.1 : ℝ) ^ 2)) =
          (RRank a U.D1 j.1 (U.arm_le α hj_arm) : ℝ) / (Cbin n j.1 : ℝ) := by
        field_simp [ne_of_gt hCj_pos]
      calc ((cRank a U.A1 j.1 (U.arm_le α hj_arm) : ℝ) -
              (cRank a U.D1 j.1 (U.arm_le α hj_arm) : ℝ)) / (Cbin n j.1 : ℝ)
          ≤ (RRank a U.D1 j.1 (U.arm_le α hj_arm) : ℝ) / (Cbin n j.1 : ℝ) :=
            div_le_div_of_nonneg_right hsubR (le_of_lt hCj_pos)
        _ = (Cbin n j.1 : ℝ) * ((RRank a U.D1 j.1 (U.arm_le α hj_arm) : ℝ) /
              ((Cbin n j.1 : ℝ) ^ 2)) := hcan.symm
        _ ≤ (Cbin n j.1 : ℝ) * ((RRank a U.D1 (lastSrc n α) (U.last_le α) : ℝ) /
              ((Cbin n (lastSrc n α) : ℝ) ^ 2)) := hmul
    have hsum_le :
        (∑ j ∈ (offBandSources n α).attach,
          ((cRank a U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
           (cRank a U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) / (Cbin n j.1 : ℝ)) ≤
        (((endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2)) *
          (∑ j ∈ offBandSources n α, (Cbin n j : ℝ))) *
          ((RRank a U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ)) := by
      have h1 := Finset.sum_le_sum hpt
      rw [← Finset.sum_mul, Finset.sum_attach (offBandSources n α) (fun j => (Cbin n j : ℝ))] at h1
      have hrew :
          (∑ j ∈ offBandSources n α, (Cbin n j : ℝ)) *
            ((RRank a U.D1 (lastSrc n α) (U.last_le α) : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2)) =
          (((endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2)) *
            (∑ j ∈ offBandSources n α, (Cbin n j : ℝ))) *
            ((RRank a U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ)) := by
        field_simp [ne_of_gt hd_pos, ne_of_gt hCp_pos]
      linarith
    have hout := U.ce.outside α
    calc _ ≤ (((endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2)) *
              (∑ j ∈ offBandSources n α, (Cbin n j : ℝ))) *
              ((RRank a U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ)) := hsum_le
      _ ≤ (8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ))) *
            ((RRank a U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ)) :=
          mul_le_mul_of_nonneg_right hout (by positivity)
      _ = 8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ)) *
            (RRank a U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ) := by ring
  -- Step 3: Exact decomposition of `Ξ(A₁) - Ξ(D₁)`
  have hXi_diff :
      U.Xi U.A1 - U.Xi U.D1 =
      (∑ α : ArmT, ∑ j ∈ (offBandSources n α).attach,
        ((cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
         (cRank (U.families α) U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
          (Cbin n j.1 : ℝ)) +
      ((∑ α : ArmT, ∑ j ∈ (bandSources n α).attach,
        ((cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
         (cRank (U.families α) U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
          (Cbin n j.1 : ℝ)) -
      ((U.Kend U.A1 : ℝ) - (U.Kend U.D1 : ℝ) + (U.Tloss U.H : ℝ)) / (endDim n : ℝ)) := by
    have hT_A1 : U.Tloss U.A1 = U.Tloss U.D1 + U.Tloss U.H := U.Tloss_union hdisj_D1H
    have hsplit_c : ∀ α : ArmT,
        (∑ j ∈ (armSources n α).attach,
          (cRank (U.families α) U.A1 j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ)) -
        (∑ j ∈ (armSources n α).attach,
          (cRank (U.families α) U.D1 j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ)) =
        (∑ j ∈ (offBandSources n α).attach,
          ((cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
           (cRank (U.families α) U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
            (Cbin n j.1 : ℝ)) +
        (∑ j ∈ (bandSources n α).attach,
          ((cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
           (cRank (U.families α) U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
            (Cbin n j.1 : ℝ)) := by
      intro α
      let f : ℕ → ℝ := fun j =>
        if hj : j ≤ n then
          ((cRank (U.families α) U.A1 j hj : ℝ) - (cRank (U.families α) U.D1 j hj : ℝ)) /
            (Cbin n j : ℝ)
        else 0
      rw [← Finset.sum_sub_distrib]
      have hL : (∑ j ∈ (armSources n α).attach,
          ((cRank (U.families α) U.A1 j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ) -
           (cRank (U.families α) U.D1 j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ))) =
          ∑ j ∈ armSources n α, f j := by
        rw [← Finset.sum_attach (armSources n α) f]
        refine Finset.sum_congr rfl (fun j _ => by simp [f, U.arm_le α j.2, sub_div])
      have hR1 : (∑ j ∈ (offBandSources n α).attach,
          ((cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
           (cRank (U.families α) U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
            (Cbin n j.1 : ℝ)) = ∑ j ∈ offBandSources n α, f j := by
        rw [← Finset.sum_attach (offBandSources n α) f]
        refine Finset.sum_congr rfl (fun j _ => by simp [f, U.arm_le α (Finset.mem_filter.mp j.2).1])
      have hR2 : (∑ j ∈ (bandSources n α).attach,
          ((cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
           (cRank (U.families α) U.D1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
            (Cbin n j.1 : ℝ)) = ∑ j ∈ bandSources n α, f j := by
        rw [← Finset.sum_attach (bandSources n α) f]
        refine Finset.sum_congr rfl (fun j _ => by simp [f, U.arm_le α (Finset.mem_filter.mp j.2).1])
      rw [hL, hR1, hR2, ← Finset.sum_union (offBandSources_disj_bandSources n α),
        offBandSources_union_bandSources]
    unfold TRun.Xi
    rw [hT_A1]
    push_cast
    rw [sum_armT, sum_armT, sum_armT, sum_armT]
    have h0 := hsplit_c .ordArm
    have h1 := hsplit_c .tagArm
    ring_nf at h0 h1 ⊢
    linarith
  -- Step 4: Combine with `Xi_D1_bound`, `P_tCut_bound`, `cross23_24.6`, and `gaps25`
  have hD1 := Xi_D1_bound U
  have hPt := P_tCut_bound U
  have hcross := (cross23_24 K n ι L plan n3 slot dLift U).2.2.2.2.2
  have hgaps := gaps25 K n ι L plan n3 slot dLift hooks U
  have hgap_arm : ∀ α : ArmT,
      (betaArm n α + 8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ))) *
        ((RRank (U.families α) U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ)) ≤
      etaCost n * U.LambdaArm α + etaCost n * ((U.qArm α : ℝ) / (endDim n : ℝ)) := by
    intro α
    have hcoef : betaArm n α + 8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ)) ≤
        (2 : ℝ) ^ (-(n : ℝ) / 50) + 8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ)) := by
      linarith [U.ce.early α]
    have hnn_sum : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) / 50) + 8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ)) := by
      positivity
    have hR := hgaps.2.2.1 α
    calc (betaArm n α + 8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ))) *
          ((RRank (U.families α) U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ))
        ≤ ((2 : ℝ) ^ (-(n : ℝ) / 50) + 8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ))) *
            ((RRank (U.families α) U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ ((2 : ℝ) ^ (-(n : ℝ) / 50) + 8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ))) *
            ((L_n_cost n : ℝ) * (U.LambdaArm α + (U.qArm α : ℝ) / (endDim n : ℝ))) :=
          mul_le_mul_of_nonneg_left hR hnn_sum
      _ = etaCost n * U.LambdaArm α + etaCost n * ((U.qArm α : ℝ) / (endDim n : ℝ)) := by
          unfold etaCost; ring
  have heta_Etr : etaCost n * (U.LambdaArm .ordArm + U.LambdaArm .tagArm) ≤ U.E_tr / 2 := by
    have hLam_nn : 0 ≤ U.LambdaArm .ordArm + U.LambdaArm .tagArm := by
      unfold TRun.LambdaArm; positivity
    have h1 : 2 * (etaCost n * (U.LambdaArm .ordArm + U.LambdaArm .tagArm)) ≤
        Real.exp (-8 * Real.sqrt (n : ℝ)) * (U.LambdaArm .ordArm + U.LambdaArm .tagArm) := by
      calc 2 * (etaCost n * (U.LambdaArm .ordArm + U.LambdaArm .tagArm))
          = (2 * etaCost n) * (U.LambdaArm .ordArm + U.LambdaArm .tagArm) := by ring
        _ ≤ Real.exp (-8 * Real.sqrt (n : ℝ)) * (U.LambdaArm .ordArm + U.LambdaArm .tagArm) :=
            mul_le_mul_of_nonneg_right U.ce.transfer.2.1 hLam_nn
    linarith [hgaps.2.1]
  have hga0 := hgap_arm .ordArm
  have hga1 := hgap_arm .tagArm
  have hob0 := hoff_band .ordArm
  have hob1 := hoff_band .tagArm
  rw [hH_band_sum, sum_armT] at hXi_diff
  rw [sum_armT] at hD1 ⊢
  ring_nf at hXi_diff hD1 hPt hcross hob0 hob1 hga0 hga1 heta_Etr ⊢
  linarith

/-! ### Contract 22/25: `tailT` (`q`-split, scalar remainder `ℛ`, `C11` strict `< 1/4`, `T(V) ≥ d|V|/2`) -/

/-- Single-arm tail remainder scalar `ℛ_α = ∑_{j ∈ L_α} R_j^α(C) / C_j`. -/
noncomputable def tailRemArm {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) : ℝ :=
  ∑ j ∈ (armSources n α).attach,
    (RRank (U.families α) U.Cset j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ)

/-- Total tail remainder scalar `ℛ = ℛ₀ + ℛ₁` (scalar per `REVIEW86_NOTE.md` `D01`). -/
noncomputable def tailRem {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) : ℝ :=
  tailRemArm U .ordArm + tailRemArm U .tagArm

/-- Contract 22/25: `tailT`.
1. `q₀ + q₁ = (K_end(C) - K_end(A₁)) + (κ₀ + κ₁)`
2. `ℛ ≤ TailCoeff n C_{ℓ₀} * |V|`
3. `TailCoeff n C_{ℓ₀} < 1/4` (strict `C11`)
4. `T(V) ≥ d * |V| / 2`. -/
theorem tailT (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n)
    (plan : UpstreamNumericPlan) (n3 : 3 ≤ n)
    (slot : SlotHooks K n ι L (by omega)) (dLift : GridLift K n ι L)
    (U : TRun K n ι L plan n3 slot dLift) :
    U.qArm .ordArm + U.qArm .tagArm =
      (U.Kend U.Cset - U.Kend U.A1) + (U.kappaArm .ordArm + U.kappaArm .tagArm) ∧
    tailRem U ≤ (TailCoeff n (endDim n) : ℝ) * (U.V.card : ℝ) ∧
    TailCoeff n (endDim n) < (1 : ℚ) / 4 ∧
    (endDim n : ℝ) * (U.V.card : ℝ) / 2 ≤ (U.Tloss U.V : ℝ) := by
  -- Part 1: `∑ q_α = K_end[S₀] + ∑ κ_α`
  have hq_split : U.qArm .ordArm + U.qArm .tagArm =
      (U.Kend U.Cset - U.Kend U.A1) + (U.kappaArm .ordArm + U.kappaArm .tagArm) := by
    have hm1 : ∀ α : ArmT,
        kRank (U.families α) U.A1 (endDeg n α) (U.end_le α) ≤
          kRank (U.families α) U.Cset (endDeg n α) (U.end_le α) := fun α =>
      (ranks_mono (U.families α) Finset.subset_union_left (endDeg n α) (U.end_le α)).2.1
    have hm2 : ∀ α : ArmT,
        kRank (U.families α) U.Cset (endDeg n α) (U.end_le α) ≤
          kRank (U.families α) Finset.univ (endDeg n α) (U.end_le α) := fun α =>
      (ranks_mono (U.families α) (Finset.subset_univ U.Cset) (endDeg n α) (U.end_le α)).2.1
    have h10 := hm1 .ordArm; have h11 := hm1 .tagArm
    have h20 := hm2 .ordArm; have h21 := hm2 .tagArm
    unfold TRun.qArm TRun.kappaArm TRun.Kend
    rw [sum_armT, sum_armT]
    omega
  -- Part 2: `tailRem U ≤ TailCoeff n (endDim n) * |V|`
  have htail_rem : tailRem U ≤ (TailCoeff n (endDim n) : ℝ) * (U.V.card : ℝ) := by
    set a := tCut n
    set r := midR n
    have ha_pos : 1 ≤ a := U.ce.cut.1
    have ha_lt : a < n := U.ce.cut.2.1
    have ha_le : a ≤ n := le_of_lt ha_lt
    have hCa_pos : (0 : ℝ) < (Cbin n a : ℝ) := by exact_mod_cast Nat.choose_pos ha_le
    -- Width bound on `V`: `c_a^β(V) ≤ |V| * choose(Nat.pred (r + a), a)`
    have hc_V_a : ∀ β : ArmT,
        cRank (U.families β) U.V a ha_le ≤ U.V.card * Nat.choose (Nat.pred (r + a)) a := by
      intro β
      have hH_V : ∀ i ∈ U.V, slot.Htrue i a ≤ Nat.choose (Nat.pred (r + a)) a := by
        intro i hi
        have hwi : slot.width i ≤ r := (U.mem_V i).mp hi
        have hwb := slot.widthBoundH i a ha_le
        have h1 : slot.Htrue i a ≤ slot.phiDim i a := hwb.1
        have h2 : slot.phiDim i a ≤ (if a = 0 then 1 else if slot.width i = 0 then 0
            else Nat.choose (slot.width i + a - 1) a) := hwb.2.1
        have ha0 : a ≠ 0 := by omega
        simp only [ha0, ↓reduceIte] at h2
        split_ifs at h2 with hw0
        · exact le_trans (le_trans h1 h2) (Nat.zero_le _)
        · exact le_trans (le_trans h1 h2) (Nat.choose_le_choose a (by rw [Nat.pred_eq_sub_one]; omega))
      calc cRank (U.families β) U.V a ha_le
          ≤ zRank (U.families β) U.V a ha_le := SlotHooks.cRank_le_zRank _ _ _ _
        _ ≤ ∑ i ∈ U.V, slot.Htrue i a := slot.zRank_le_sum_Htrue _ _ _ _
        _ ≤ ∑ _i ∈ U.V, Nat.choose (Nat.pred (r + a)) a := Finset.sum_le_sum hH_V
        _ = U.V.card * Nat.choose (Nat.pred (r + a)) a := by rw [Finset.sum_const, smul_eq_mul]
    -- Complement identity `Finset.univ \ U.Cset = U.V`
    have hcomp_CV : Finset.univ \ U.Cset = U.V := U.sdiff_Cset_eq_V
    -- Pointwise bound for every `α : ArmT` and `j ∈ armSources n α`
    have hpt : ∀ (α : ArmT) (j : ℕ) (hj : j ∈ armSources n α),
        (RRank (U.families α) U.Cset j (U.arm_le α hj) : ℝ) / (Cbin n j : ℝ) ≤
        (Cbin n j : ℝ) *
          ((U.V.card : ℝ) * (Nat.choose (Nat.pred (r + a)) a : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by
      intro α j hj
      have hj_lt : j < n := U.arm_lt α hj
      have hj_le : j ≤ n := le_of_lt hj_lt
      have hCj_pos : (0 : ℝ) < (Cbin n j : ℝ) := by exact_mod_cast Nat.choose_pos hj_le
      have hval_other : ∀ m, a ≤ m → m ≤ n → (U.families α.other).valid m := by
        intro m hm1 hm2
        cases α.other
        · change m ≤ n; exact hm2
        · change 1 ≤ m ∧ m ≤ n; exact ⟨le_trans ha_pos hm1, hm2⟩
      by_cases hj0 : j = 0
      · -- `j = 0` only occurs on `.ordArm`; use `zeroSplitT`
        subst hj0
        cases α with
        | tagArm =>
          have hodd := Nat.odd_iff.mp U.window.ends.2.1
          have hmod := (Finset.mem_filter.mp hj).2
          omega
        | ordArm =>
          by_cases hCne : U.Cset.Nonempty
          · have hR0 : RRank (U.families .ordArm) U.Cset 0 (Nat.zero_le n) = 0 :=
              (zeroSplitT K n ι L n3 U.nz dLift U.Cset).1 hCne
            rw [hR0]
            simp only [Nat.cast_zero, zero_div]
            positivity
          · have hCe : U.Cset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
            have hVu : U.V = Finset.univ := by rw [← hcomp_CV, hCe]; simp
            have hzs := (zeroSplitT K n ι L n3 U.nz dLift U.Cset).2 hCe
            have hR1 : RRank (U.families .ordArm) U.Cset 0 (Nat.zero_le n) = 1 := hzs.1
            have hc1 : cRank (U.families .tagArm) U.V n le_rfl = 1 := by rw [hVu]; exact hzs.2
            have hdesc := slot.cRank_descent (U.families .tagArm) U.V ha_le le_rfl
              (fun m hm1 hm2 => hval_other m hm1 hm2) (U.families_contact .tagArm)
            rw [hc1, show Cbin n n = 1 by unfold Cbin; exact Nat.choose_self n] at hdesc
            rw [hR1, show Cbin n 0 = 1 by unfold Cbin; exact Nat.choose_zero_right n]
            simp only [Nat.cast_one, one_pow, div_one, one_mul] at hdesc ⊢
            have hc_V_R : (cRank (U.families .tagArm) U.V a ha_le : ℝ) ≤
                (U.V.card : ℝ) * (Nat.choose (Nat.pred (r + a)) a : ℝ) := by
              exact_mod_cast hc_V_a .tagArm
            exact le_trans hdesc (div_le_div_of_nonneg_right hc_V_R (by positivity))
      · -- `1 ≤ j < n`: apply `cross22` and descend from `n - j` to `a`
        have hj1 : 1 ≤ j ∧ j < n := ⟨by omega, hj_lt⟩
        have hcr := cross22 K n ι L n3 dLift U.Cset j hj1 α
        rw [hcomp_CV] at hcr
        have ha_le_nj : a ≤ n - j := by
          have h1 := (Finset.mem_filter.mp hj).2
          have h2 : j < endDeg n α := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          have h3 := (U.window.last α).1
          have h4 := (U.window.last α).2.2.2.2
          unfold a r tCut midR at *; omega
        have hdesc := slot.cRank_descent (U.families α.other) U.V ha_le_nj (Nat.sub_le n j)
          (fun m hm1 hm2 => hval_other m hm1 (le_trans hm2 (Nat.sub_le n j))) (U.families_contact α.other)
        have hsymm : Cbin n (n - j) = Cbin n j := Nat.choose_symm hj_le
        rw [hsymm] at hdesc
        have hc_V_R : (cRank (U.families α.other) U.V a ha_le : ℝ) ≤
            (U.V.card : ℝ) * (Nat.choose (Nat.pred (r + a)) a : ℝ) := by
          exact_mod_cast hc_V_a α.other
        have hstep1 : (cRank (U.families α.other) U.V (n - j) (Nat.sub_le n j) : ℝ) /
            ((Cbin n j : ℝ) ^ 2) ≤
            (U.V.card : ℝ) * (Nat.choose (Nat.pred (r + a)) a : ℝ) / ((Cbin n a : ℝ) ^ 2) :=
          le_trans hdesc (div_le_div_of_nonneg_right hc_V_R (by positivity))
        have hcrR : (RRank (U.families α) U.Cset j hj_le : ℝ) ≤
            (cRank (U.families α.other) U.V (n - j) (Nat.sub_le n j) : ℝ) := by
          exact_mod_cast hcr
        have hmul := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hCj_pos)
        have hcan : (Cbin n j : ℝ) * ((cRank (U.families α.other) U.V (n - j) (Nat.sub_le n j) : ℝ) /
            ((Cbin n j : ℝ) ^ 2)) =
            (cRank (U.families α.other) U.V (n - j) (Nat.sub_le n j) : ℝ) / (Cbin n j : ℝ) := by
          field_simp [ne_of_gt hCj_pos]
        calc (RRank (U.families α) U.Cset j hj_le : ℝ) / (Cbin n j : ℝ)
            ≤ (cRank (U.families α.other) U.V (n - j) (Nat.sub_le n j) : ℝ) / (Cbin n j : ℝ) :=
              div_le_div_of_nonneg_right hcrR (le_of_lt hCj_pos)
          _ = (Cbin n j : ℝ) * ((cRank (U.families α.other) U.V (n - j) (Nat.sub_le n j) : ℝ) /
                ((Cbin n j : ℝ) ^ 2)) := hcan.symm
          _ ≤ (Cbin n j : ℝ) *
                ((U.V.card : ℝ) * (Nat.choose (Nat.pred (r + a)) a : ℝ) / ((Cbin n a : ℝ) ^ 2)) := hmul
    -- Sum over both arms and identify `TailCoeff n (endDim n)`
    have harm_rem : ∀ α : ArmT,
        tailRemArm U α ≤ (∑ j ∈ armSources n α, (Cbin n j : ℝ)) *
          ((U.V.card : ℝ) * (Nat.choose (Nat.pred (r + a)) a : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by
      intro α
      unfold tailRemArm
      have h1 := Finset.sum_le_sum (fun j (_ : j ∈ (armSources n α).attach) => hpt α j.1 j.2)
      rw [← Finset.sum_mul, Finset.sum_attach (armSources n α) (fun j => (Cbin n j : ℝ))] at h1
      exact h1
    have hmass : (∑ j ∈ armSources n .ordArm, (Cbin n j : ℝ)) +
        (∑ j ∈ armSources n .tagArm, (Cbin n j : ℝ)) = (G n : ℝ) - (endDim n : ℝ) := by
      have hm := U.window.mass.2.2
      rw [sum_armT] at hm
      have hmR : (∑ j ∈ armSources n .ordArm, (Cbin n j : ℝ)) +
          (∑ j ∈ armSources n .tagArm, (Cbin n j : ℝ)) + (endDim n : ℝ) = (G n : ℝ) := by
        exact_mod_cast hm
      linarith
    have htc_cast : (TailCoeff n (endDim n) : ℝ) =
        ((G n : ℝ) - (endDim n : ℝ)) * (Nat.choose (Nat.pred (r + a)) a : ℝ) /
          ((Cbin n a : ℝ) ^ 2) := by
      unfold TailCoeff
      push_cast
      rfl
    unfold tailRem
    have h0 := harm_rem .ordArm
    have h1 := harm_rem .tagArm
    rw [htc_cast]
    calc tailRemArm U .ordArm + tailRemArm U .tagArm
        ≤ ((∑ j ∈ armSources n .ordArm, (Cbin n j : ℝ)) +
           (∑ j ∈ armSources n .tagArm, (Cbin n j : ℝ))) *
            ((U.V.card : ℝ) * (Nat.choose (Nat.pred (r + a)) a : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by
          linarith
      _ = ((G n : ℝ) - (endDim n : ℝ)) *
            ((U.V.card : ℝ) * (Nat.choose (Nat.pred (r + a)) a : ℝ) / ((Cbin n a : ℝ) ^ 2)) := by
          rw [hmass]
      _ = (((G n : ℝ) - (endDim n : ℝ)) * (Nat.choose (Nat.pred (r + a)) a : ℝ) /
            ((Cbin n a : ℝ) ^ 2)) * (U.V.card : ℝ) := by ring
  -- Part 3: Strict `C11` bound `TailCoeff n (endDim n) < 1 / 4`
  have hC11 : TailCoeff n (endDim n) < (1 : ℚ) / 4 := U.ce.tail
  -- Part 4: Tail height loss `T(V) ≥ d * |V| / 2`
  have hTV : (endDim n : ℝ) * (U.V.card : ℝ) / 2 ≤ (U.Tloss U.V : ℝ) := by
    have hH_le_half : ∀ i ∈ U.V, 2 * slot.Htrue i (endDeg n .ordArm) ≤ endDim n := by
      intro i hi
      have hwi : slot.width i ≤ midR n := (U.mem_V i).mp hi
      have hwb := (slot.widthBoundH i (endDeg n .ordArm) (U.end_le .ordArm)).2.2 hwi
      have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · have hend : endDeg n .ordArm = midR n - 1 := by unfold endDeg; simp [h0]
        have heven : n = 2 * midR n ∧ 2 ≤ midR n := by unfold midR; omega
        have hcase := (hwb.2.2 heven).1
        unfold endDim SlotHooks.Htrue
        rw [hend]
        exact hcase
      · have hend : endDeg n .ordArm = midR n := by unfold endDeg; simp [h1]
        unfold endDim SlotHooks.Htrue
        rw [hend]
        exact hwb.1
      · have hend : endDeg n .ordArm = midR n := by unfold endDeg; simp [h2]
        unfold endDim SlotHooks.Htrue
        rw [hend]
        exact hwb.1
      · have hend : endDeg n .ordArm = n - midR n := by unfold endDeg midR; simp [h3]; omega
        have hCeq : Cbin n (n - midR n) = Cbin n (midR n) :=
          Nat.choose_symm (by unfold midR; omega)
        unfold endDim SlotHooks.Htrue
        rw [hend, hwb.2.1, hCeq]
        exact hwb.1
    have hsum_le : 2 * U.Hsum U.V ≤ endDim n * U.V.card := by
      unfold TRun.Hsum
      rw [Finset.mul_sum]
      calc ∑ i ∈ U.V, 2 * slot.Htrue i (endDeg n .ordArm)
          ≤ ∑ _i ∈ U.V, endDim n := Finset.sum_le_sum hH_le_half
        _ = U.V.card * endDim n := by rw [Finset.sum_const, smul_eq_mul]
        _ = endDim n * U.V.card := mul_comm _ _
    have hT_eq : U.Tloss U.V + U.Hsum U.V = endDim n * U.V.card :=
      Nat.sub_add_cancel (U.Hsum_le_mul U.V)
    have hnat : endDim n * U.V.card ≤ 2 * U.Tloss U.V := by omega
    have hR : (endDim n : ℝ) * (U.V.card : ℝ) ≤ 2 * (U.Tloss U.V : ℝ) := by exact_mod_cast hnat
    linarith
  exact ⟨hq_split, htail_rem, hC11, hTV⟩

/-! ### Contract 23/25: `budget28` (Global unweighted length inequality) -/

/-- Contract 23/25: `budget28`. Incorporates `S₀` (narrow band + `gaps25`) and `V` (`tailT`)
into `early27` and `cross23_24` (using `σ` exactly once and preserving both `D_early` and `D_start`). -/
theorem budget28 (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n)
    (plan : UpstreamNumericPlan) (n3 : 3 ≤ n)
    (slot : SlotHooks K n ι L (by omega)) (dLift : GridLift K n ι L)
    (hooks : GrowthAndMarkHooks K n ι L (by omega) plan slot)
    (U : TRun K n ι L plan n3 slot dLift) :
    (G n : ℝ) - (Fintype.card ι : ℝ) ≤
      - (1 - (2 : ℝ) ^ (-(n : ℝ) / 20000)) * (U.X.card : ℝ) -
      D_early U - D_start U - U.E_tr / 2 -
      (U.S0.card : ℝ) / 2 - (U.V.card : ℝ) / 4 -
      (1 - 2 * (n : ℝ) ^ (-(4 : ℝ))) *
        (((U.kappaArm .ordArm + U.kappaArm .tagArm : ℕ) : ℝ) / (endDim n : ℝ)) := by
  have hd_pos : (0 : ℝ) < (endDim n : ℝ) := by exact_mod_cast U.window.mass.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcross := cross23_24 K n ι L plan n3 slot dLift U
  have hearly := early27 K n ι L plan n3 slot dLift hooks U
  have htail := tailT K n ι L plan n3 slot dLift U
  have hgaps := gaps25 K n ι L plan n3 slot dLift hooks U
  have hdisj_A1S : Disjoint U.A1 U.S0 := by
    unfold TRun.A1 TRun.D1
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨U.disj_XS, U.disj_DS⟩, U.disj_HS⟩
  -- Step 1: Narrow-band and off-narrow-band bounds for `S₀` (`Cset = A₁ ∪ S₀`)
  have hS0_narrow : ∀ α : ArmT,
      (∑ j ∈ (narrowBandSources n α).attach,
        ((cRank (U.families α) U.Cset j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
         (cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
          (Cbin n j.1 : ℝ)) ≤
      (n : ℝ) ^ (-(11 : ℝ)) * (U.S0.card : ℝ) := by
    intro α
    let a := U.families α
    have hpt : ∀ j ∈ (narrowBandSources n α).attach,
        ((cRank a U.Cset j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
         (cRank a U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) / (Cbin n j.1 : ℝ) ≤
        (n : ℝ) ^ (-(12 : ℝ)) * (U.S0.card : ℝ) := by
      intro j _
      have hj_arm := (Finset.mem_filter.mp j.2).1
      have hj_le := U.arm_le α hj_arm
      have hCj_pos : (0 : ℝ) < (Cbin n j.1 : ℝ) := by exact_mod_cast Nat.choose_pos hj_le
      have hj_band : j.1 ∈ insert (endDeg n α) (bandSources n α) :=
        Finset.mem_insert_of_mem (narrowBandSources_subset_bandSources n U.window α j.2)
      -- `c(C) - c(A₁) ≤ z(S₀) ≤ ∑_{i ∈ S₀} H_{i, j} ≤ |S₀| * n^(-12) * C_j`
      have hc_le_zS : cRank a U.Cset j.1 hj_le ≤ cRank a U.A1 j.1 hj_le + zRank a U.S0 j.1 hj_le := by
        have h1 := (contact_eq a U.Cset j.1 hj_le).1
        have h2 := (contact_eq a U.A1 j.1 hj_le).1
        have hm := (ranks_mono a (Finset.subset_union_left (s₁ := U.A1) (s₂ := U.S0)) j.1 hj_le).2.1
        have hsub := zRank_subadditive a U.A1 U.S0 j.1 hj_le
        unfold TRun.Cset at *
        omega
      have hzS_le : (zRank a U.S0 j.1 hj_le : ℝ) ≤
          (U.S0.card : ℝ) * ((n : ℝ) ^ (-(12 : ℝ)) * (Cbin n j.1 : ℝ)) := by
        have hz_sum : (zRank a U.S0 j.1 hj_le : ℝ) ≤ ∑ i ∈ U.S0, (slot.Htrue i j.1 : ℝ) := by
          exact_mod_cast slot.zRank_le_sum_Htrue a U.S0 j.1 hj_le
        calc (zRank a U.S0 j.1 hj_le : ℝ)
            ≤ ∑ i ∈ U.S0, (slot.Htrue i j.1 : ℝ) := hz_sum
          _ ≤ ∑ _i ∈ U.S0, ((n : ℝ) ^ (-(12 : ℝ)) * (Cbin n j.1 : ℝ)) := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              have hscb := ((U.mem_S0 i).mp hi).2.2 α j.1 hj_band
              have hH_phi : (slot.Htrue i j.1 : ℝ) ≤ (slot.phiDim i j.1 : ℝ) := by
                exact_mod_cast slot.Htrue_le_phiDim i j.1 hj_le
              exact le_trans hH_phi hscb
          _ = (U.S0.card : ℝ) * ((n : ℝ) ^ (-(12 : ℝ)) * (Cbin n j.1 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hdiff_R : (cRank a U.Cset j.1 hj_le : ℝ) - (cRank a U.A1 j.1 hj_le : ℝ) ≤
          (zRank a U.S0 j.1 hj_le : ℝ) := by
        have : (cRank a U.Cset j.1 hj_le : ℝ) ≤
            (cRank a U.A1 j.1 hj_le : ℝ) + (zRank a U.S0 j.1 hj_le : ℝ) := by
          exact_mod_cast hc_le_zS
        linarith
      calc ((cRank a U.Cset j.1 hj_le : ℝ) - (cRank a U.A1 j.1 hj_le : ℝ)) / (Cbin n j.1 : ℝ)
          ≤ ((U.S0.card : ℝ) * ((n : ℝ) ^ (-(12 : ℝ)) * (Cbin n j.1 : ℝ))) / (Cbin n j.1 : ℝ) :=
            div_le_div_of_nonneg_right (le_trans hdiff_R hzS_le) (le_of_lt hCj_pos)
        _ = (n : ℝ) ^ (-(12 : ℝ)) * (U.S0.card : ℝ) := by field_simp [ne_of_gt hCj_pos]
    have hcard_le : (narrowBandSources n α).card ≤ n := by
      have hsub : narrowBandSources n α ⊆ Finset.range (endDeg n α) :=
        Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range] at hc
      exact le_trans hc (U.end_le α)
    have hpow_eq : (n : ℝ) * (n : ℝ) ^ (-(12 : ℝ)) = (n : ℝ) ^ (-(11 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      norm_num
    calc _ ≤ ∑ _j ∈ (narrowBandSources n α).attach, ((n : ℝ) ^ (-(12 : ℝ)) * (U.S0.card : ℝ)) :=
            Finset.sum_le_sum hpt
      _ = ((narrowBandSources n α).card : ℝ) * ((n : ℝ) ^ (-(12 : ℝ)) * (U.S0.card : ℝ)) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((n : ℝ) ^ (-(12 : ℝ)) * (U.S0.card : ℝ)) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ = ((n : ℝ) * (n : ℝ) ^ (-(12 : ℝ))) * (U.S0.card : ℝ) := by ring
      _ = (n : ℝ) ^ (-(11 : ℝ)) * (U.S0.card : ℝ) := by rw [hpow_eq]
  have hS0_offNarrow : ∀ α : ArmT,
      (∑ j ∈ (offNarrowSources n α).attach,
        ((cRank (U.families α) U.Cset j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
         (cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
          (Cbin n j.1 : ℝ)) ≤
      (n : ℝ) ^ (-(5 : ℝ)) * ((U.qArm α : ℝ) / (endDim n : ℝ)) := by
    intro α
    let a := U.families α
    have hCp_pos : (0 : ℝ) < (Cbin n (lastSrc n α) : ℝ) := by
      exact_mod_cast Nat.choose_pos (U.last_le α)
    have hpt : ∀ j ∈ (offNarrowSources n α).attach,
        ((cRank a U.Cset j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
         (cRank a U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) / (Cbin n j.1 : ℝ) ≤
        (Cbin n j.1 : ℝ) * ((RRank a U.A1 (lastSrc n α) (U.last_le α) : ℝ) /
          ((Cbin n (lastSrc n α) : ℝ) ^ 2)) := by
      intro j _
      have hj_arm := (Finset.mem_filter.mp j.2).1
      have hj_le_p : j.1 ≤ lastSrc n α := by
        have h1 := (Finset.mem_filter.mp hj_arm).1
        have h2 := (Finset.mem_filter.mp hj_arm).2
        have h3 := Finset.mem_range.mp h1
        have h4 := (U.window.last α).1
        omega
      have hCj_pos : (0 : ℝ) < (Cbin n j.1 : ℝ) := by
        exact_mod_cast Nat.choose_pos (U.arm_le α hj_arm)
      have hC_comm : U.Cset = U.S0 ∪ U.A1 := Finset.union_comm U.A1 U.S0
      have hsub : cRank a U.Cset j.1 (U.arm_le α hj_arm) ≤
          cRank a U.A1 j.1 (U.arm_le α hj_arm) + RRank a U.A1 j.1 (U.arm_le α hj_arm) := by
        rw [hC_comm]
        exact slot.cRank_sub_le_RRank a U.A1 U.S0 j.1 (U.arm_le α hj_arm) (U.arm_surjective α hj_arm)
      have hsubR : (cRank a U.Cset j.1 (U.arm_le α hj_arm) : ℝ) -
          (cRank a U.A1 j.1 (U.arm_le α hj_arm) : ℝ) ≤
          (RRank a U.A1 j.1 (U.arm_le α hj_arm) : ℝ) := by
        have : (cRank a U.Cset j.1 (U.arm_le α hj_arm) : ℝ) ≤
            (cRank a U.A1 j.1 (U.arm_le α hj_arm) : ℝ) +
              (RRank a U.A1 j.1 (U.arm_le α hj_arm) : ℝ) := by exact_mod_cast hsub
        linarith
      have hasc := slot.RRank_ascent a U.A1 hj_le_p (U.last_le α)
        (U.arm_interval_valid α hj_arm (U.last_le α)) (U.families_contact α)
        (U.arm_surjective α hj_arm) (U.last_surjective α)
      have hmul := mul_le_mul_of_nonneg_left hasc (le_of_lt hCj_pos)
      have hcan : (Cbin n j.1 : ℝ) * ((RRank a U.A1 j.1 (U.arm_le α hj_arm) : ℝ) /
          ((Cbin n j.1 : ℝ) ^ 2)) =
          (RRank a U.A1 j.1 (U.arm_le α hj_arm) : ℝ) / (Cbin n j.1 : ℝ) := by
        field_simp [ne_of_gt hCj_pos]
      calc ((cRank a U.Cset j.1 (U.arm_le α hj_arm) : ℝ) -
              (cRank a U.A1 j.1 (U.arm_le α hj_arm) : ℝ)) / (Cbin n j.1 : ℝ)
          ≤ (RRank a U.A1 j.1 (U.arm_le α hj_arm) : ℝ) / (Cbin n j.1 : ℝ) :=
            div_le_div_of_nonneg_right hsubR (le_of_lt hCj_pos)
        _ = (Cbin n j.1 : ℝ) * ((RRank a U.A1 j.1 (U.arm_le α hj_arm) : ℝ) /
              ((Cbin n j.1 : ℝ) ^ 2)) := hcan.symm
        _ ≤ (Cbin n j.1 : ℝ) * ((RRank a U.A1 (lastSrc n α) (U.last_le α) : ℝ) /
              ((Cbin n (lastSrc n α) : ℝ) ^ 2)) := hmul
    have hsum_le := Finset.sum_le_sum hpt
    rw [← Finset.sum_mul, Finset.sum_attach (offNarrowSources n α) (fun j => (Cbin n j : ℝ))] at hsum_le
    have hrew :
        (∑ j ∈ offNarrowSources n α, (Cbin n j : ℝ)) *
          ((RRank a U.A1 (lastSrc n α) (U.last_le α) : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2)) =
        (((endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2)) *
          (∑ j ∈ offNarrowSources n α, (Cbin n j : ℝ))) *
          ((RRank a U.A1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ)) := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hCp_pos]
    have hR_A1 : (RRank a U.A1 (lastSrc n α) (U.last_le α) : ℝ) ≤
        ((n : ℝ) ^ (4 : ℕ)) * (U.qArm α : ℝ) := by
      have h1 : RRank a U.A1 (lastSrc n α) (U.last_le α) ≤ n ^ 4 * U.qArm α :=
        le_trans (hgaps.2.2.2 α) (Nat.mul_le_mul_right _ (Jstar_le_pow4 K n (by omega)))
      exact_mod_cast h1
    calc _ ≤ (((endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2)) *
              (∑ j ∈ offNarrowSources n α, (Cbin n j : ℝ))) *
              ((RRank a U.A1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ)) := by
            linarith
      _ ≤ (8 * (n : ℝ) ^ (-(19 : ℝ))) *
            ((((n : ℝ) ^ (4 : ℕ)) * (U.qArm α : ℝ)) / (endDim n : ℝ)) := by
          apply mul_le_mul (U.ce.narrow α) (div_le_div_of_nonneg_right hR_A1 (le_of_lt hd_pos))
            (by positivity) (by positivity)
      _ = (8 * (n : ℝ) ^ (-(19 : ℝ)) * (n : ℝ) ^ (4 : ℕ)) * ((U.qArm α : ℝ) / (endDim n : ℝ)) := by
          ring
      _ ≤ (n : ℝ) ^ (-(5 : ℝ)) * ((U.qArm α : ℝ) / (endDim n : ℝ)) :=
          mul_le_mul_of_nonneg_right U.ce.height.2.1 (by positivity)
  -- Step 2: `S₀` height loss and `K_end[S₀] ≤ 2 d |S₀|`
  have hT_S0 : (1 - (n : ℝ) ^ (-(12 : ℝ))) * (U.S0.card : ℝ) ≤ (U.Tloss U.S0 : ℝ) / (endDim n : ℝ) := by
    have hH_le : (U.Hsum U.S0 : ℝ) ≤ (U.S0.card : ℝ) * ((n : ℝ) ^ (-(12 : ℝ)) * (endDim n : ℝ)) := by
      unfold TRun.Hsum
      rw [Nat.cast_sum]
      calc ∑ i ∈ U.S0, (slot.Htrue i (endDeg n .ordArm) : ℝ)
          ≤ ∑ _i ∈ U.S0, ((n : ℝ) ^ (-(12 : ℝ)) * (endDim n : ℝ)) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hscb := ((U.mem_S0 i).mp hi).2.2 .ordArm (endDeg n .ordArm)
              (Finset.mem_insert_self _ _)
            have hH_phi : (slot.Htrue i (endDeg n .ordArm) : ℝ) ≤
                (slot.phiDim i (endDeg n .ordArm) : ℝ) := by
              exact_mod_cast slot.Htrue_le_phiDim i (endDeg n .ordArm) (U.end_le .ordArm)
            exact le_trans hH_phi hscb
        _ = (U.S0.card : ℝ) * ((n : ℝ) ^ (-(12 : ℝ)) * (endDim n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hnat : U.Tloss U.S0 + U.Hsum U.S0 = endDim n * U.S0.card :=
      Nat.sub_add_cancel (U.Hsum_le_mul U.S0)
    have hR : (U.Tloss U.S0 : ℝ) = (endDim n : ℝ) * (U.S0.card : ℝ) - (U.Hsum U.S0 : ℝ) := by
      have : (U.Tloss U.S0 : ℝ) + (U.Hsum U.S0 : ℝ) = (endDim n : ℝ) * (U.S0.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [hR]
    calc (1 - (n : ℝ) ^ (-(12 : ℝ))) * (U.S0.card : ℝ)
        = ((endDim n : ℝ) * (U.S0.card : ℝ) -
            (U.S0.card : ℝ) * ((n : ℝ) ^ (-(12 : ℝ)) * (endDim n : ℝ))) / (endDim n : ℝ) := by
          field_simp [ne_of_gt hd_pos]
      _ ≤ ((endDim n : ℝ) * (U.S0.card : ℝ) - (U.Hsum U.S0 : ℝ)) / (endDim n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hd_pos)
  have hKend_S0_le : ((U.Kend U.Cset - U.Kend U.A1 : ℕ) : ℝ) / (endDim n : ℝ) ≤
      2 * (U.S0.card : ℝ) := by
    have harm_k : ∀ α : ArmT,
        kRank (U.families α) U.Cset (endDeg n α) (U.end_le α) -
          kRank (U.families α) U.A1 (endDeg n α) (U.end_le α) ≤ endDim n * U.S0.card := by
      intro α
      have h1 := (contact_eq (U.families α) U.Cset (endDeg n α) (U.end_le α)).1
      have h2 := (contact_eq (U.families α) U.A1 (endDeg n α) (U.end_le α)).1
      have hm := (ranks_mono (U.families α) (Finset.subset_union_left (s₁ := U.A1) (s₂ := U.S0))
        (endDeg n α) (U.end_le α)).2.2.1
      have hsub := zRank_subadditive (U.families α) U.A1 U.S0 (endDeg n α) (U.end_le α)
      have hzS : zRank (U.families α) U.S0 (endDeg n α) (U.end_le α) ≤ endDim n * U.S0.card := by
        calc zRank (U.families α) U.S0 (endDeg n α) (U.end_le α)
            ≤ ∑ i ∈ U.S0, slot.Htrue i (endDeg n α) := slot.zRank_le_sum_Htrue _ _ _ _
          _ ≤ ∑ _i ∈ U.S0, Cbin n (endDeg n α) :=
              Finset.sum_le_sum (fun i _ => slot.Htrue_le_Cbin i (endDeg n α) (U.end_le α))
          _ = U.S0.card * Cbin n (endDeg n α) := by rw [Finset.sum_const, smul_eq_mul]
          _ = endDim n * U.S0.card := by rw [U.endDim_eq_arm α, mul_comm]
      unfold TRun.Cset at *
      omega
    have hm_all : U.Kend U.A1 ≤ U.Kend U.Cset := by
      unfold TRun.Kend TRun.Cset
      rw [sum_armT, sum_armT]
      have h0 := (ranks_mono (U.families .ordArm) (Finset.subset_union_left (s₁ := U.A1) (s₂ := U.S0))
        (endDeg n .ordArm) (U.end_le .ordArm)).2.1
      have h1 := (ranks_mono (U.families .tagArm) (Finset.subset_union_left (s₁ := U.A1) (s₂ := U.S0))
        (endDeg n .tagArm) (U.end_le .tagArm)).2.1
      omega
    have hnat : U.Kend U.Cset - U.Kend U.A1 ≤ 2 * (endDim n * U.S0.card) := by
      have h0 := harm_k .ordArm
      have h1 := harm_k .tagArm
      have m0 := (ranks_mono (U.families .ordArm) (Finset.subset_union_left (s₁ := U.A1) (s₂ := U.S0))
        (endDeg n .ordArm) (U.end_le .ordArm)).2.1
      have m1 := (ranks_mono (U.families .tagArm) (Finset.subset_union_left (s₁ := U.A1) (s₂ := U.S0))
        (endDeg n .tagArm) (U.end_le .tagArm)).2.1
      unfold TRun.Kend TRun.Cset at h0 h1 ⊢
      rw [sum_armT, sum_armT]
      omega
    rw [div_le_iff₀ hd_pos]
    have hR : ((U.Kend U.Cset - U.Kend U.A1 : ℕ) : ℝ) ≤ 2 * ((endDim n : ℝ) * (U.S0.card : ℝ)) := by
      exact_mod_cast hnat
    linarith
  -- Step 3: `Ξ(C) - Ξ(A₁)` bound
  have hXi_CA1 :
      U.Xi U.Cset - U.Xi U.A1 ≤
      - (U.S0.card : ℝ) / 2 -
      3 * (n : ℝ) ^ (-(4 : ℝ)) * (((U.Kend U.Cset - U.Kend U.A1 : ℕ) : ℝ) / (endDim n : ℝ)) +
      (n : ℝ) ^ (-(5 : ℝ)) * (((U.qArm .ordArm : ℝ) + (U.qArm .tagArm : ℝ)) / (endDim n : ℝ)) := by
    have hT_C : U.Tloss U.Cset = U.Tloss U.A1 + U.Tloss U.S0 := U.Tloss_union hdisj_A1S
    have hm_all : U.Kend U.A1 ≤ U.Kend U.Cset := by
      unfold TRun.Kend TRun.Cset
      rw [sum_armT, sum_armT]
      have h0 := (ranks_mono (U.families .ordArm) (Finset.subset_union_left (s₁ := U.A1) (s₂ := U.S0))
        (endDeg n .ordArm) (U.end_le .ordArm)).2.1
      have h1 := (ranks_mono (U.families .tagArm) (Finset.subset_union_left (s₁ := U.A1) (s₂ := U.S0))
        (endDeg n .tagArm) (U.end_le .tagArm)).2.1
      omega
    have hsplit_c : ∀ α : ArmT,
        (∑ j ∈ (armSources n α).attach,
          (cRank (U.families α) U.Cset j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ)) -
        (∑ j ∈ (armSources n α).attach,
          (cRank (U.families α) U.A1 j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ)) =
        (∑ j ∈ (offNarrowSources n α).attach,
          ((cRank (U.families α) U.Cset j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
           (cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
            (Cbin n j.1 : ℝ)) +
        (∑ j ∈ (narrowBandSources n α).attach,
          ((cRank (U.families α) U.Cset j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
           (cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
            (Cbin n j.1 : ℝ)) := by
      intro α
      let f : ℕ → ℝ := fun j =>
        if hj : j ≤ n then
          ((cRank (U.families α) U.Cset j hj : ℝ) - (cRank (U.families α) U.A1 j hj : ℝ)) /
            (Cbin n j : ℝ)
        else 0
      rw [← Finset.sum_sub_distrib]
      have hL : (∑ j ∈ (armSources n α).attach,
          ((cRank (U.families α) U.Cset j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ) -
           (cRank (U.families α) U.A1 j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ))) =
          ∑ j ∈ armSources n α, f j := by
        rw [← Finset.sum_attach (armSources n α) f]
        refine Finset.sum_congr rfl (fun j _ => by simp [f, U.arm_le α j.2, sub_div])
      have hR1 : (∑ j ∈ (offNarrowSources n α).attach,
          ((cRank (U.families α) U.Cset j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
           (cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
            (Cbin n j.1 : ℝ)) = ∑ j ∈ offNarrowSources n α, f j := by
        rw [← Finset.sum_attach (offNarrowSources n α) f]
        refine Finset.sum_congr rfl (fun j _ => by simp [f, U.arm_le α (Finset.mem_filter.mp j.2).1])
      have hR2 : (∑ j ∈ (narrowBandSources n α).attach,
          ((cRank (U.families α) U.Cset j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ) -
           (cRank (U.families α) U.A1 j.1 (U.arm_le α (Finset.mem_filter.mp j.2).1) : ℝ)) /
            (Cbin n j.1 : ℝ)) = ∑ j ∈ narrowBandSources n α, f j := by
        rw [← Finset.sum_attach (narrowBandSources n α) f]
        refine Finset.sum_congr rfl (fun j _ => by simp [f, U.arm_le α (Finset.mem_filter.mp j.2).1])
      rw [hL, hR1, hR2, ← Finset.sum_union (offNarrowSources_disj_narrowBandSources n α),
        offNarrowSources_union_narrowBandSources]
    have hK_nn : (0 : ℝ) ≤ ((U.Kend U.Cset - U.Kend U.A1 : ℕ) : ℝ) / (endDim n : ℝ) := by positivity
    have hK_diff : ((U.Kend U.Cset : ℝ) - (U.Kend U.A1 : ℝ)) / (endDim n : ℝ) =
        ((U.Kend U.Cset - U.Kend U.A1 : ℕ) : ℝ) / (endDim n : ℝ) := by
      rw [Nat.cast_sub hm_all]
    have hD0 := U.ce.height.1
    have hS0_trade :
        2 * ((n : ℝ) ^ (-(11 : ℝ)) * (U.S0.card : ℝ)) -
          (1 - (n : ℝ) ^ (-(12 : ℝ))) * (U.S0.card : ℝ) ≤
        - (U.S0.card : ℝ) / 2 -
          3 * (n : ℝ) ^ (-(4 : ℝ)) * (((U.Kend U.Cset - U.Kend U.A1 : ℕ) : ℝ) / (endDim n : ℝ)) := by
      have h1 : (1 - (n : ℝ) ^ (-(12 : ℝ)) - 2 * (n : ℝ) ^ (-(11 : ℝ))) * (U.S0.card : ℝ) ≥
          ((1 : ℝ) / 2 + 6 * (n : ℝ) ^ (-(4 : ℝ))) * (U.S0.card : ℝ) :=
        mul_le_mul_of_nonneg_right hD0 (Nat.cast_nonneg _)
      have h2 : 3 * (n : ℝ) ^ (-(4 : ℝ)) * (((U.Kend U.Cset - U.Kend U.A1 : ℕ) : ℝ) / (endDim n : ℝ)) ≤
          6 * (n : ℝ) ^ (-(4 : ℝ)) * (U.S0.card : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hKend_S0_le
          (show 0 ≤ 3 * (n : ℝ) ^ (-(4 : ℝ)) by positivity)
        linarith
      linarith
    have h0n := hS0_narrow .ordArm; have h1n := hS0_narrow .tagArm
    have h0o := hS0_offNarrow .ordArm; have h1o := hS0_offNarrow .tagArm
    have hs0 := hsplit_c .ordArm; have hs1 := hsplit_c .tagArm
    unfold TRun.Xi
    rw [hT_C, sum_armT, sum_armT]
    push_cast
    have hdiv_K :
        (((U.Kend U.Cset : ℝ) + ((U.Tloss U.A1 : ℝ) + (U.Tloss U.S0 : ℝ))) / (endDim n : ℝ)) -
        (((U.Kend U.A1 : ℝ) + (U.Tloss U.A1 : ℝ)) / (endDim n : ℝ)) =
        ((U.Kend U.Cset - U.Kend U.A1 : ℕ) : ℝ) / (endDim n : ℝ) +
          (U.Tloss U.S0 : ℝ) / (endDim n : ℝ) := by
      rw [← hK_diff]; ring
    have hq_add :
        (n : ℝ) ^ (-(5 : ℝ)) * ((U.qArm .ordArm : ℝ) / (endDim n : ℝ)) +
        (n : ℝ) ^ (-(5 : ℝ)) * ((U.qArm .tagArm : ℝ) / (endDim n : ℝ)) =
        (n : ℝ) ^ (-(5 : ℝ)) * (((U.qArm .ordArm : ℝ) + (U.qArm .tagArm : ℝ)) / (endDim n : ℝ)) := by
      ring
    linarith
  -- Step 4: Exact `Ξ(M) - Ξ(C) = tailRem U - (T(V) + ∑ κ_α) / d`
  have hXi_MC :
      U.Xi Finset.univ - U.Xi U.Cset =
      tailRem U -
        ((U.Tloss U.V : ℝ) + ((U.kappaArm .ordArm + U.kappaArm .tagArm : ℕ) : ℝ)) / (endDim n : ℝ) := by
    have hT_M : U.Tloss Finset.univ = U.Tloss U.Cset + U.Tloss U.V := by
      rw [← U.Cset_union_V]
      exact U.Tloss_union U.disj_Cset_V
    have hK_M : (U.Kend Finset.univ : ℝ) - (U.Kend U.Cset : ℝ) =
        ((U.kappaArm .ordArm + U.kappaArm .tagArm : ℕ) : ℝ) := by
      have hm0 := (ranks_mono (U.families .ordArm) (Finset.subset_univ U.Cset)
        (endDeg n .ordArm) (U.end_le .ordArm)).2.1
      have hm1 := (ranks_mono (U.families .tagArm) (Finset.subset_univ U.Cset)
        (endDeg n .tagArm) (U.end_le .tagArm)).2.1
      have hnat : U.Kend U.Cset + (U.kappaArm .ordArm + U.kappaArm .tagArm) = U.Kend Finset.univ := by
        unfold TRun.Kend TRun.kappaArm
        rw [sum_armT, sum_armT]
        omega
      have hR : (U.Kend U.Cset : ℝ) + ((U.kappaArm .ordArm + U.kappaArm .tagArm : ℕ) : ℝ) =
          (U.Kend Finset.univ : ℝ) := by exact_mod_cast hnat
      linarith
    have hc_arm : ∀ α : ArmT,
        (∑ j ∈ (armSources n α).attach,
          (cRank (U.families α) Finset.univ j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ)) -
        (∑ j ∈ (armSources n α).attach,
          (cRank (U.families α) U.Cset j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ)) =
        tailRemArm U α := by
      intro α
      rw [← Finset.sum_sub_distrib]
      unfold tailRemArm
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hRM := U.arm_recover_zero α j.2
      have hRcM := slot.RRank_add_cRank_eq (U.families α) Finset.univ j.1
        (U.arm_le α j.2) (U.arm_surjective α j.2)
      have hRcC := slot.RRank_add_cRank_eq (U.families α) U.Cset j.1
        (U.arm_le α j.2) (U.arm_surjective α j.2)
      have hdiff_nat : cRank (U.families α) Finset.univ j.1 (U.arm_le α j.2) =
          cRank (U.families α) U.Cset j.1 (U.arm_le α j.2) +
          RRank (U.families α) U.Cset j.1 (U.arm_le α j.2) := by omega
      have hdiff_R : (cRank (U.families α) Finset.univ j.1 (U.arm_le α j.2) : ℝ) -
          (cRank (U.families α) U.Cset j.1 (U.arm_le α j.2) : ℝ) =
          (RRank (U.families α) U.Cset j.1 (U.arm_le α j.2) : ℝ) := by
        have : (cRank (U.families α) Finset.univ j.1 (U.arm_le α j.2) : ℝ) =
            (cRank (U.families α) U.Cset j.1 (U.arm_le α j.2) : ℝ) +
            (RRank (U.families α) U.Cset j.1 (U.arm_le α j.2) : ℝ) := by exact_mod_cast hdiff_nat
        linarith
      rw [← sub_div, hdiff_R]
    unfold TRun.Xi tailRem
    rw [hT_M, sum_armT, sum_armT]
    push_cast
    have hc0 := hc_arm .ordArm
    have hc1 := hc_arm .tagArm
    have hdiv_eq :
        ((U.Kend Finset.univ : ℝ) + ((U.Tloss U.Cset : ℝ) + (U.Tloss U.V : ℝ))) / (endDim n : ℝ) -
        ((U.Kend U.Cset : ℝ) + (U.Tloss U.Cset : ℝ)) / (endDim n : ℝ) =
        ((U.Tloss U.V : ℝ) + ((U.kappaArm .ordArm + U.kappaArm .tagArm : ℕ) : ℝ)) / (endDim n : ℝ) := by
      rw [← sub_div]
      congr 1
      linarith [hK_M]
    push_cast at hdiv_eq ⊢
    linarith
  -- Step 5: Assemble all four segments (`cross23_24.5` + `early27` + `hXi_CA1` + `hXi_MC` + `tailT`)
  have htail_lt4 : (TailCoeff n (endDim n) : ℝ) < (1 : ℝ) / 4 := by
    have hq := (Rat.cast_lt (K := ℝ)).mpr htail.2.2.1
    norm_num at hq
    exact hq
  have hV_net : tailRem U - (U.Tloss U.V : ℝ) / (endDim n : ℝ) ≤ - (U.V.card : ℝ) / 4 := by
    have h1 : tailRem U ≤ ((1 : ℝ) / 4) * (U.V.card : ℝ) :=
      le_trans htail.2.1 (mul_le_mul_of_nonneg_right (le_of_lt htail_lt4) (Nat.cast_nonneg _))
    have h2 : (U.V.card : ℝ) / 2 ≤ (U.Tloss U.V : ℝ) / (endDim n : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      linarith [htail.2.2.2]
    linarith
  have hq_total :
      (etaCost n + (n : ℝ) ^ (-(5 : ℝ))) *
        (((U.qArm .ordArm : ℝ) + (U.qArm .tagArm : ℝ)) / (endDim n : ℝ)) ≤
      2 * (n : ℝ) ^ (-(4 : ℝ)) * (((U.Kend U.Cset - U.Kend U.A1 : ℕ) : ℝ) / (endDim n : ℝ)) +
      2 * (n : ℝ) ^ (-(4 : ℝ)) * (((U.kappaArm .ordArm + U.kappaArm .tagArm : ℕ) : ℝ) / (endDim n : ℝ)) := by
    have hq_eq : (U.qArm .ordArm : ℝ) + (U.qArm .tagArm : ℝ) =
        ((U.Kend U.Cset - U.Kend U.A1 : ℕ) : ℝ) +
          ((U.kappaArm .ordArm + U.kappaArm .tagArm : ℕ) : ℝ) := by
      exact_mod_cast htail.1
    have hmul := mul_le_mul_of_nonneg_right U.ce.height.2.2
      (show 0 ≤ (((U.qArm .ordArm : ℝ) + (U.qArm .tagArm : ℝ)) / (endDim n : ℝ)) by positivity)
    rw [hq_eq, add_div] at hmul ⊢
    rw [← mul_add]
    exact hmul
  have hK_eat :
      2 * (n : ℝ) ^ (-(4 : ℝ)) * (((U.Kend U.Cset - U.Kend U.A1 : ℕ) : ℝ) / (endDim n : ℝ)) -
      3 * (n : ℝ) ^ (-(4 : ℝ)) * (((U.Kend U.Cset - U.Kend U.A1 : ℕ) : ℝ) / (endDim n : ℝ)) ≤ 0 := by
    have hnn : 0 ≤ (n : ℝ) ^ (-(4 : ℝ)) * (((U.Kend U.Cset - U.Kend U.A1 : ℕ) : ℝ) / (endDim n : ℝ)) := by
      positivity
    linarith
  have hearly_main := hearly.2.2.2.2
  rw [sum_armT] at hearly_main
  have hGm := hcross.2.2.2.2.1
  have hq_rewrite :
      etaCost n * ((U.qArm .ordArm : ℝ) / (endDim n : ℝ) + (U.qArm .tagArm : ℝ) / (endDim n : ℝ)) +
      (n : ℝ) ^ (-(5 : ℝ)) * (((U.qArm .ordArm : ℝ) + (U.qArm .tagArm : ℝ)) / (endDim n : ℝ)) =
      (etaCost n + (n : ℝ) ^ (-(5 : ℝ))) *
        (((U.qArm .ordArm : ℝ) + (U.qArm .tagArm : ℝ)) / (endDim n : ℝ)) := by ring
  have hkappa_div :
      ((U.Tloss U.V : ℝ) + ((U.kappaArm .ordArm + U.kappaArm .tagArm : ℕ) : ℝ)) / (endDim n : ℝ) =
      (U.Tloss U.V : ℝ) / (endDim n : ℝ) +
        ((U.kappaArm .ordArm + U.kappaArm .tagArm : ℕ) : ℝ) / (endDim n : ℝ) := add_div _ _ _
  linarith

/-! ### Zero-extension & support restriction for `SlotHooks` and `GrowthAndMarkHooks` -/

/-- Embedding `↥S ↪ ι`. -/
def subtypeEmb {ι : Type v} (S : Finset ι) : ↥S ↪ ι :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Zero-extension of an `EvalFamily` from a subset `↥S` to the ambient index set `ι`. -/
noncomputable def extEvalFamily {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (S : Finset ι) (a : EvalFamily K n ↥S (fun i => L i.1) n2) :
    EvalFamily K n ι L n2 where
  tagged := a.tagged
  valid := a.valid
  e := fun i j => if hi : i ∈ S then a.e ⟨i, hi⟩ j else 0
  π := a.π
  multQ := fun j hj vj vj2 Q hQ => by
    obtain ⟨μ, hμ⟩ := a.multQ j hj vj vj2 Q hQ
    refine ⟨μ, fun x => ⟨fun i => ?_, (hμ x).2⟩⟩
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte]
      exact (hμ x).1 ⟨i, hi⟩
    · simp only [hi, ↓reduceDIte, LinearMap.zero_apply, map_zero]

theorem extEvalFamily_contactEdge {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (S : Finset ι) (a : EvalFamily K n ↥S (fun i => L i.1) n2) {m : ℕ}
    (hc : ContactEdge a m) : ContactEdge (extEvalFamily S a) m := by
  refine ⟨hc.lower, hc.upper, fun f => ?_⟩
  obtain ⟨μ, hμ⟩ := hc.lift f
  refine ⟨μ, fun x => ⟨fun i => ?_, (hμ x).2⟩⟩
  by_cases hi : i ∈ S
  · simp only [extEvalFamily, hi, ↓reduceDIte]
    exact (hμ x).1 ⟨i, hi⟩
  · simp only [extEvalFamily, hi, ↓reduceDIte]
    change (0 : Op K n (m + 1)) = opTransport (by omega) (mulOp K n 1 m f (0 : Op K n m))
    rw [map_zero, map_zero]

theorem extEvalFamily_singleMap {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (S : Finset ι) (a : EvalFamily K n ↥S (fun i => L i.1) n2)
    (i : ↥S) (j : ℕ) (hj : j ≤ n) :
    singleMap (extEvalFamily S a) i.1 j hj = singleMap a i j hj := by
  apply LinearMap.ext; intro x
  change diff K n j n hj ((if hi : i.1 ∈ S then a.e ⟨i.1, hi⟩ j else 0) x) (term K n (L i.1)) =
    diff K n j n hj (a.e i j x) (term K n (L i.1))
  simp only [i.2, ↓reduceDIte]

theorem extEvalFamily_singleMap_notMem {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (S : Finset ι) (a : EvalFamily K n ↥S (fun i => L i.1) n2)
    {i : ι} (hi : i ∉ S) (j : ℕ) (hj : j ≤ n) :
    singleMap (extEvalFamily S a) i j hj = 0 := by
  apply LinearMap.ext; intro x
  change diff K n j n hj ((if hi' : i ∈ S then a.e ⟨i, hi'⟩ j else 0) x) (term K n (L i)) = 0
  simp only [hi, ↓reduceDIte]
  change (diff K n j n hj 0) (term K n (L i)) = 0
  rw [map_zero, LinearMap.zero_apply]

theorem extEvalFamily_ker_evalMap {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (S : Finset ι) (a : EvalFamily K n ↥S (fun i => L i.1) n2)
    (E : Finset ↥S) (j : ℕ) (hj : j ≤ n) :
    LinearMap.ker (evalMap (extEvalFamily S a) (E.map (subtypeEmb S)) j hj) =
      LinearMap.ker (evalMap a E j hj) := by
  ext x
  change evalMap (extEvalFamily S a) (E.map (subtypeEmb S)) j hj x = 0 ↔ evalMap a E j hj x = 0
  simp only [funext_iff, Pi.zero_apply]
  constructor
  · intro h ⟨i, hi⟩
    have hm : i.1 ∈ E.map (subtypeEmb S) := Finset.mem_map.mpr ⟨i, hi, rfl⟩
    have hx := h ⟨i.1, hm⟩
    change singleMap (extEvalFamily S a) i.1 j hj x = 0 at hx
    rwa [extEvalFamily_singleMap] at hx
  · intro h ⟨y, hy⟩
    rcases Finset.mem_map.mp hy with ⟨i, hi, rfl⟩
    change singleMap (extEvalFamily S a) i.1 j hj x = 0
    rw [extEvalFamily_singleMap]
    exact h ⟨i, hi⟩

theorem extEvalFamily_ker_evalMap_univ {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (S : Finset ι) (a : EvalFamily K n ↥S (fun i => L i.1) n2)
    (j : ℕ) (hj : j ≤ n) :
    LinearMap.ker (evalMap (extEvalFamily S a) Finset.univ j hj) =
      LinearMap.ker (evalMap a Finset.univ j hj) := by
  ext x
  change evalMap (extEvalFamily S a) Finset.univ j hj x = 0 ↔ evalMap a Finset.univ j hj x = 0
  simp only [funext_iff, Pi.zero_apply]
  constructor
  · intro h ⟨i, _⟩
    have hx := h ⟨i.1, Finset.mem_univ i.1⟩
    change singleMap (extEvalFamily S a) i.1 j hj x = 0 at hx
    rwa [extEvalFamily_singleMap] at hx
  · intro h ⟨y, _⟩
    change singleMap (extEvalFamily S a) y j hj x = 0
    by_cases hy : y ∈ S
    · have h1 := h ⟨⟨y, hy⟩, Finset.mem_univ _⟩
      rwa [extEvalFamily_singleMap S a ⟨y, hy⟩]
    · rw [extEvalFamily_singleMap_notMem S a hy]
      rfl

theorem extEvalFamily_ranks {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (S : Finset ι) (a : EvalFamily K n ↥S (fun i => L i.1) n2)
    (E : Finset ↥S) (j : ℕ) (hj : j ≤ n) :
    zRank (extEvalFamily S a) (E.map (subtypeEmb S)) j hj = zRank a E j hj ∧
    kRank (extEvalFamily S a) (E.map (subtypeEmb S)) j hj = kRank a E j hj ∧
    cRank (extEvalFamily S a) (E.map (subtypeEmb S)) j hj = cRank a E j hj ∧
    RRank (extEvalFamily S a) (E.map (subtypeEmb S)) j hj = RRank a E j hj := by
  have hker := extEvalFamily_ker_evalMap S a E j hj
  have hz : zRank (extEvalFamily S a) (E.map (subtypeEmb S)) j hj = zRank a E j hj := by
    unfold zRank
    have h1 := LinearMap.finrank_range_add_finrank_ker (evalMap (extEvalFamily S a) (E.map (subtypeEmb S)) j hj)
    have h2 := LinearMap.finrank_range_add_finrank_ker (evalMap a E j hj)
    have h1' : Module.finrank K (LinearMap.range (evalMap (extEvalFamily S a) (E.map (subtypeEmb S)) j hj)) +
        Module.finrank K (LinearMap.ker (evalMap a E j hj)) =
        Module.finrank K (evalSpace K n a.tagged j) := by
      rw [← hker]
      exact h1
    omega
  have hk : kRank (extEvalFamily S a) (E.map (subtypeEmb S)) j hj = kRank a E j hj := by
    unfold kRank
    have h1 := stepRank (evalMap (extEvalFamily S a) (E.map (subtypeEmb S)) j hj)
      (LinearMap.ker (targetMap (extEvalFamily S a) j hj))
    have h2 := stepRank (evalMap a E j hj) (LinearMap.ker (targetMap a j hj))
    have h1' : Module.finrank K (LinearMap.ker (targetMap a j hj)) =
        Module.finrank K (LinearMap.range ((evalMap (extEvalFamily S a) (E.map (subtypeEmb S)) j hj).domRestrict
          (LinearMap.ker (targetMap (extEvalFamily S a) j hj)))) +
        Module.finrank K ↥(LinearMap.ker (targetMap a j hj) ⊓ LinearMap.ker (evalMap a E j hj)) := by
      rw [← hker]
      exact h1
    omega
  have hkc1 := (contact_eq (extEvalFamily S a) (E.map (subtypeEmb S)) j hj).1
  have hkc2 := (contact_eq a E j hj).1
  have hRc1 := (contact_eq (extEvalFamily S a) (E.map (subtypeEmb S)) j hj).2
  have hRc2 := (contact_eq a E j hj).2
  have hT : Module.finrank K (LinearMap.range (targetMap (extEvalFamily S a) j hj)) =
      Module.finrank K (LinearMap.range (targetMap a j hj)) := rfl
  refine ⟨hz, hk, by omega, by omega⟩

theorem extEvalFamily_kRank_univ {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (S : Finset ι) (a : EvalFamily K n ↥S (fun i => L i.1) n2)
    (j : ℕ) (hj : j ≤ n) :
    kRank (extEvalFamily S a) Finset.univ j hj = kRank a Finset.univ j hj := by
  unfold kRank
  have hker := extEvalFamily_ker_evalMap_univ S a j hj
  have h1 := stepRank (evalMap (extEvalFamily S a) Finset.univ j hj)
    (LinearMap.ker (targetMap (extEvalFamily S a) j hj))
  have h2 := stepRank (evalMap a Finset.univ j hj) (LinearMap.ker (targetMap a j hj))
  have h1' : Module.finrank K (LinearMap.ker (targetMap a j hj)) =
      Module.finrank K (LinearMap.range ((evalMap (extEvalFamily S a) Finset.univ j hj).domRestrict
        (LinearMap.ker (targetMap (extEvalFamily S a) j hj)))) +
      Module.finrank K ↥(LinearMap.ker (targetMap a j hj) ⊓ LinearMap.ker (evalMap a Finset.univ j hj)) := by
    rw [← hker]
    exact h1
  omega

theorem extEvalFamily_inc {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (S : Finset ι) (a : EvalFamily K n ↥S (fun i => L i.1) n2)
    (E : Finset ↥S) (i : ↥S) (j : ℕ) (hj : j ≤ n) :
    vInc (extEvalFamily S a) (E.map (subtypeEmb S)) i.1 j hj = vInc a E i j hj ∧
    bInc (extEvalFamily S a) (E.map (subtypeEmb S)) i.1 j hj = bInc a E i j hj := by
  have hker := extEvalFamily_ker_evalMap S a E j hj
  have hs := extEvalFamily_singleMap S a i j hj
  constructor
  · unfold vInc
    have h1 := stepRank (singleMap (extEvalFamily S a) i.1 j hj)
      (LinearMap.ker (evalMap (extEvalFamily S a) (E.map (subtypeEmb S)) j hj))
    have h2 := stepRank (singleMap a i j hj) (LinearMap.ker (evalMap a E j hj))
    have h1' : Module.finrank K (LinearMap.ker (evalMap a E j hj)) =
        Module.finrank K (LinearMap.range ((singleMap (extEvalFamily S a) i.1 j hj).domRestrict
          (LinearMap.ker (evalMap (extEvalFamily S a) (E.map (subtypeEmb S)) j hj)))) +
        Module.finrank K ↥(LinearMap.ker (evalMap a E j hj) ⊓ LinearMap.ker (singleMap a i j hj)) := by
      rw [← hker, ← hs]
      exact h1
    omega
  · unfold bInc
    have h1 := stepRank (singleMap (extEvalFamily S a) i.1 j hj)
      (LinearMap.ker (evalMap (extEvalFamily S a) (E.map (subtypeEmb S)) j hj) ⊓
        LinearMap.ker (targetMap (extEvalFamily S a) j hj))
    have h2 := stepRank (singleMap a i j hj)
      (LinearMap.ker (evalMap a E j hj) ⊓ LinearMap.ker (targetMap a j hj))
    have h1' : Module.finrank K ↥(LinearMap.ker (evalMap a E j hj) ⊓ LinearMap.ker (targetMap a j hj)) =
        Module.finrank K (LinearMap.range ((singleMap (extEvalFamily S a) i.1 j hj).domRestrict
          (LinearMap.ker (evalMap (extEvalFamily S a) (E.map (subtypeEmb S)) j hj) ⊓
            LinearMap.ker (targetMap (extEvalFamily S a) j hj)))) +
        Module.finrank K ↥((LinearMap.ker (evalMap a E j hj) ⊓ LinearMap.ker (targetMap a j hj)) ⊓
          LinearMap.ker (singleMap a i j hj)) := by
      rw [← hker, ← hs]
      exact h1
    omega

/-- Restriction of `SlotHooks` to any subset `S : Finset ι`. -/
noncomputable def SlotHooks.restrict {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (S : Finset ι) :
    SlotHooks K n ↥S (fun i => L i.1) n2 where
  Phi i j := slot.Phi i.1 j
  instAddPhi i j := slot.instAddPhi i.1 j
  instModPhi i j := slot.instModPhi i.1 j
  instFinPhi i j := slot.instFinPhi i.1 j
  Qi i j := slot.Qi i.1 j
  instAddQi i j := slot.instAddQi i.1 j
  instModQi i j := slot.instModQi i.1 j
  instFinQi i j := slot.instFinQi i.1 j
  quotMap i j := slot.quotMap i.1 j
  quotMap_surjective i j := slot.quotMap_surjective i.1 j
  readMap i j hj := slot.readMap i.1 j hj
  embQi i j hj := slot.embQi i.1 j hj
  embQi_injective i j hj := slot.embQi_injective i.1 j hj
  embQi_readMap i j hj f := slot.embQi_readMap i.1 j hj f
  mulPhi i j := slot.mulPhi i.1 j
  innerDim i j := slot.innerDim i.1 j
  outerDim i j := slot.outerDim i.1 j
  innerDim_eq i j hj := slot.innerDim_eq i.1 j hj
  outerDim_eq i j hj := slot.outerDim_eq i.1 j hj
  pair_true i j hj := slot.pair_true i.1 j hj
  pair_true_eval i j hj f g := slot.pair_true_eval i.1 j hj f g
  board_rank_eq j hj := slot.board_rank_eq j hj
  FullAt := slot.FullAt
  FullAt_width i := slot.FullAt_width i.1
  FullAt_Htrue i j hj := slot.FullAt_Htrue i.1 j hj
  FullAt_doubleShadow a E i hi hfull j hj2 vj vj2 := by
    have hi' : i.1 ∉ E.map (subtypeEmb S) := by
      intro hm; rcases Finset.mem_map.mp hm with ⟨x, hx, hxEq⟩
      exact hi (Subtype.ext hxEq ▸ hx)
    have hds := slot.FullAt_doubleShadow (extEvalFamily S a) (E.map (subtypeEmb S)) i.1 hi' hfull j hj2 vj vj2
    rw [(extEvalFamily_inc S a E i j (by omega)).1, (extEvalFamily_inc S a E i (j + 2) hj2).2] at hds
    exact hds
  widthBoundH i j hj := slot.widthBoundH i.1 j hj
  contactDelete a E j hj vj1 vj hc := by
    have hcd := slot.contactDelete (extEvalFamily S a) (E.map (subtypeEmb S)) j hj vj1 vj
      (extEvalFamily_contactEdge S a hc)
    rw [(extEvalFamily_ranks S a E j hj.2).2.2.1,
      (extEvalFamily_ranks S a E (j - 1) (by omega)).2.2.1] at hcd
    exact hcd
  lowSide i j hj h2j hnz v hv := slot.lowSide i.1 j hj h2j hnz v hv

/-- Extend an `IndexOrder ↥S` to an `IndexOrder ι` placing `S` strictly before `Finset.univ \ S`. -/
noncomputable def extendOrder {ι : Type v} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (ord : IndexOrder ↥S) :
    { ord' : IndexOrder ι //
      (∀ x y : ↥S, ord'.enum.symm x.1 < ord'.enum.symm y.1 ↔ ord.enum.symm x < ord.enum.symm y) ∧
      (∀ x : ↥S, ∀ y : ι, y ∉ S → ord'.enum.symm x.1 < ord'.enum.symm y) } := by
  classical
  let R : Finset ι := Finset.univ \ S
  let eR : Fin R.card ≃ ↥R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let listS : List ι := (List.finRange ord.m).map (fun s => (ord.enum s).1)
  let listR : List ι := (List.finRange R.card).map (fun s => (eR s).1)
  let Lall : List ι := listS ++ listR
  have hlenS : listS.length = ord.m := by simp [listS]
  have hlenR : listR.length = R.card := by simp [listR]
  have hmemS : ∀ x, x ∈ listS ↔ x ∈ S := fun x => by
    simp only [listS, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨s, hs⟩ => hs ▸ (ord.enum s).2, fun hx => ⟨ord.enum.symm ⟨x, hx⟩, by simp⟩⟩
  have hmemR : ∀ x, x ∈ listR ↔ x ∉ S := fun x => by
    simp only [listR, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨s, rfl⟩; exact (Finset.mem_sdiff.mp (eR s).2).2
    · intro hx
      have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      exact ⟨eR.symm ⟨x, hxR⟩, by simp⟩
  have hndS : listS.Nodup := (List.nodup_finRange _).map (fun a b h => ord.enum.injective (Subtype.ext h))
  have hndR : listR.Nodup := (List.nodup_finRange _).map (fun a b h => eR.injective (Subtype.ext h))
  have hnd : Lall.Nodup := by
    unfold Lall
    rw [List.nodup_append]
    refine ⟨hndS, hndR, fun a ha b hb hEq => ?_⟩
    subst hEq
    exact (hmemR a).mp hb ((hmemS a).mp ha)
  have hmem_all : ∀ x : ι, x ∈ Lall := fun x => by
    unfold Lall
    rw [List.mem_append, hmemS, hmemR]
    exact em (x ∈ S)
  let eAll : Fin Lall.length ≃ ι :=
    Equiv.ofBijective (fun k => Lall.get k)
      ⟨fun a b h => (List.nodup_iff_injective_get.mp hnd) h,
       fun x => List.mem_iff_get.mp (hmem_all x)⟩
  let ord' : IndexOrder ι := ⟨Lall.length, eAll⟩
  have hidxS : ∀ x : ↥S, (ord'.enum.symm x.1).val = (ord.enum.symm x).val := by
    intro x
    let k := ord.enum.symm x
    have hlt : k.val < Lall.length := by simp only [Lall, List.length_append, hlenS, hlenR]; omega
    have hget : Lall.get ⟨k.val, hlt⟩ = x.1 := by
      simp only [Lall, List.get_eq_getElem]
      rw [List.getElem_append_left (by rw [hlenS]; exact k.2)]
      simp [listS, k]
    have hsymm : ord'.enum.symm x.1 = ⟨k.val, hlt⟩ := by
      apply ord'.enum.injective; rw [Equiv.apply_symm_apply]; exact hget.symm
    rw [hsymm]
  have hidxR : ∀ y : ι, y ∉ S → ord.m ≤ (ord'.enum.symm y).val := by
    intro y hy
    have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
    let k := eR.symm ⟨y, hyR⟩
    have hlt : ord.m + k.val < Lall.length := by simp only [Lall, List.length_append, hlenS, hlenR]; omega
    have hget : Lall.get ⟨ord.m + k.val, hlt⟩ = y := by
      simp only [Lall, List.get_eq_getElem]
      rw [List.getElem_append_right (by rw [hlenS]; omega)]
      have hsub : ord.m + k.val - listS.length = k.val := by rw [hlenS]; omega
      simp only [listR, List.getElem_map, List.getElem_finRange, hsub]
      simp [k]
    have hsymm : ord'.enum.symm y = ⟨ord.m + k.val, hlt⟩ := by
      apply ord'.enum.injective; rw [Equiv.apply_symm_apply]; exact hget.symm
    rw [hsymm]; dsimp only; omega
  refine ⟨ord', fun x y => ?_, fun x y hy => ?_⟩
  · change (ord'.enum.symm x.1).val < (ord'.enum.symm y.1).val ↔
      (ord.enum.symm x).val < (ord.enum.symm y).val
    rw [hidxS x, hidxS y]
  · change (ord'.enum.symm x.1).val < (ord'.enum.symm y).val
    rw [hidxS x]
    have h1 := (ord.enum.symm x).2
    have h2 := hidxR y hy
    omega

/-- Restriction of `GrowthAndMarkHooks` to any subset `S : Finset ι`. -/
theorem GrowthAndMarkHooks.restrict {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    {plan : UpstreamNumericPlan} {slot : SlotHooks K n ι L n2}
    (hooks : GrowthAndMarkHooks K n ι L n2 plan slot) (S : Finset ι) :
    GrowthAndMarkHooks K n ↥S (fun i => L i.1) n2 plan (slot.restrict S) := by
  refine ⟨?_, ?_⟩
  · -- `growth43_step`
    intro W hloc i hnz hw hns α j hj_band hj2 E hiE a vj vj2 ρ
    have hiE' : i.1 ∉ E.map (subtypeEmb S) := by
      intro hm; rcases Finset.mem_map.mp hm with ⟨x, hx, hxEq⟩
      exact hiE (Subtype.ext hxEq ▸ hx)
    have hstep := hooks.growth43_step W hloc i.1 hnz hw hns α j hj_band hj2
      (E.map (subtypeEmb S)) hiE' (extEvalFamily S a) vj vj2 ρ
    have hdens : liftedDensity slot (extEvalFamily S a) (E.map (subtypeEmb S)) i.1 j (by omega) ρ =
        liftedDensity (slot.restrict S) a E i j (by omega) ρ := by
      unfold liftedDensity
      rw [(extEvalFamily_inc S a E i j (by omega)).1]
      cases ρ <;> rfl
    have hdel : liftedDelta slot (extEvalFamily S a) (E.map (subtypeEmb S)) i.1 j hj2 ρ =
        liftedDelta (slot.restrict S) a E i j hj2 ρ := by
      unfold liftedDelta
      rw [(extEvalFamily_inc S a E i (j + 2) hj2).2, hdens]
      cases ρ <;> rfl
    rw [hdens, hdel] at hstep
    exact hstep
  · -- `markGap_apply`
    intro p ℓ hp he a B bs q θ ψ lowSum Λ hmiss hq hθ hψ hlo hΛ hcap herr
    obtain ⟨ord', hordS, hordR⟩ := extendOrder S B.order
    let emb := subtypeEmb S
    let a' := extEvalFamily S a
    let D1' : Finset ι := B.split.D1.map emb
    let H' : Finset ι := B.split.H.map emb
    let high' : Finset ι := B.split.high.map emb
    let low' : Finset ι := B.split.low.map emb
    have hbefore : ∀ x : ↥S, ord'.beforeEl x.1 = (B.order.beforeEl x).map emb := by
      intro x
      ext y
      rw [IndexOrder.mem_beforeEl_iff, Finset.mem_map]
      constructor
      · intro hlt
        by_cases hy : y ∈ S
        · refine ⟨⟨y, hy⟩, ?_, rfl⟩
          rw [IndexOrder.mem_beforeEl_iff]
          exact (hordS ⟨y, hy⟩ x).mp hlt
        · exact absurd hlt (lt_asymm (hordR x y hy))
      · rintro ⟨z, hz, rfl⟩
        rw [IndexOrder.mem_beforeEl_iff] at hz
        exact (hordS z x).mpr hz
    let split' : ActualPartition K n ι L n2 a' ord' p (by omega) :=
      { D1 := D1'
        H := H'
        disj := Finset.disjoint_left.mpr (fun y hy1 hy2 => by
          rcases Finset.mem_map.mp hy1 with ⟨x₁, hx₁, rfl⟩
          rcases Finset.mem_map.mp hy2 with ⟨x₂, hx₂, hEq⟩
          exact Finset.disjoint_left.mp B.split.disj hx₁ (Subtype.ext hEq ▸ hx₂))
        order_D1_H := fun x hx y hy => by
          rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
          rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
          exact (hordS x' y').mpr (B.split.order_D1_H x' hx' y' hy')
        order_A1_rest := fun x hx y hy => by
          have hx_map : x ∈ (B.split.D1 ∪ B.split.H).map emb := by
            rwa [Finset.map_union]
          rcases Finset.mem_map.mp hx_map with ⟨x', hx', rfl⟩
          by_cases hyS : y ∈ S
          · have hy_not : (⟨y, hyS⟩ : ↥S) ∉ B.split.D1 ∪ B.split.H := by
              intro hmem
              apply hy
              rw [← Finset.map_union]
              exact Finset.mem_map.mpr ⟨⟨y, hyS⟩, hmem, rfl⟩
            exact (hordS x' ⟨y, hyS⟩).mpr (B.split.order_A1_rest x' hx' ⟨y, hyS⟩ hy_not)
          · exact hordR x' y hyS
        high := high'
        low := low'
        split_union := by
          change B.split.high.map emb ∪ B.split.low.map emb = B.split.H.map emb
          rw [← Finset.map_union, B.split.split_union]
        split_disj := Finset.disjoint_left.mpr (fun y hy1 hy2 => by
          rcases Finset.mem_map.mp hy1 with ⟨x₁, hx₁, rfl⟩
          rcases Finset.mem_map.mp hy2 with ⟨x₂, hx₂, hEq⟩
          exact Finset.disjoint_left.mp B.split.split_disj hx₁ (Subtype.ext hEq ▸ hx₂))
        high_def := fun i hi => by
          rcases Finset.mem_map.mp hi with ⟨x, hx, rfl⟩
          change x.1 ∈ high' ↔ Cbin n p < 2 * vInc a' (ord'.beforeEl x.1) x.1 p (by omega)
          have hmem_hi : x.1 ∈ high' ↔ x ∈ B.split.high := by
            simp only [high', Finset.mem_map]
            exact ⟨fun ⟨y, hy, hyEq⟩ => Subtype.ext hyEq ▸ hy, fun h => ⟨x, h, rfl⟩⟩
          rw [hmem_hi, hbefore x, (extEvalFamily_inc S a (B.order.beforeEl x) x p (by omega)).1]
          exact B.split.high_def x hx }
    -- Coordinatewise relabelling equivalences on `high`
    let eHi : ↥B.split.high ≃ ↥high' :=
      { toFun := fun i => ⟨i.1.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
        invFun := fun i =>
          have hS : i.1 ∈ S := by
            rcases Finset.mem_map.mp i.2 with ⟨x, _, hx⟩; exact hx ▸ x.2
          ⟨⟨i.1, hS⟩, by
            rcases Finset.mem_map.mp i.2 with ⟨x, hx, hxEq⟩
            exact (Subtype.ext hxEq : x = ⟨i.1, hS⟩) ▸ hx⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eSlot : highSlotSpace (slot.restrict S) B.split.high p ≃ₗ[K] highSlotSpace slot high' p :=
      { toFun := fun u i => u (eHi.symm i)
        invFun := fun u i => u (eHi i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => funext fun _ => rfl
        right_inv := fun _ => funext fun _ => rfl }
    let eQuot : highQuotSpace (slot.restrict S) B.split.high p ≃ₗ[K] highQuotSpace slot high' p :=
      { toFun := fun u i => u (eHi.symm i)
        invFun := fun u i => u (eHi i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => funext fun _ => rfl
        right_inv := fun _ => funext fun _ => rfl }
    let eQuot2 : highQuotSpace (slot.restrict S) B.split.high (p + 2) ≃ₗ[K]
        highQuotSpace slot high' (p + 2) :=
      { toFun := fun u i => u (eHi.symm i)
        invFun := fun u i => u (eHi i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => funext fun _ => rfl
        right_inv := fun _ => funext fun _ => rfl }
    have hPreEq : highPre a' D1' p (by omega) = highPre a B.split.D1 p (by omega) :=
      extEvalFamily_ker_evalMap S a B.split.D1 p (by omega)
    let ePre : highPre a B.split.D1 p (by omega) ≃ₗ[K] highPre a' D1' p (by omega) :=
      LinearEquiv.ofEq _ _ hPreEq.symm
    let π' : Module.End K (highSlotSpace slot high' p) :=
      eSlot.toLinearMap.comp (B.π.comp eSlot.symm.toLinearMap)
    let Hlift' : highSlotSpace slot high' p →ₗ[K] highPre a' D1' p (by omega) :=
      ePre.toLinearMap.comp (B.Hlift.comp eSlot.symm.toLinearMap)
    have hnu_comm : ∀ u, highNu slot high' p (eSlot u) = eQuot (highNu (slot.restrict S) B.split.high p u) :=
      fun _ => rfl
    have hE_comm : ∀ x, highEval slot a' D1' high' p (by omega) (ePre x) =
        eQuot (highEval (slot.restrict S) a B.split.D1 B.split.high p (by omega) x) := fun x => by
      funext i
      change slot.readMap i.1 p (by omega) (a'.e i.1 p x.1) =
        slot.readMap (eHi.symm i).1.1 p (by omega) (a.e (eHi.symm i).1 p x.1)
      have hS : i.1 ∈ S := (eHi.symm i).1.2
      simp only [a', extEvalFamily, hS, ↓reduceDIte]
      rfl
    have hidem' : π'.comp π' = π' := by
      apply LinearMap.ext; intro u
      change eSlot (B.π (eSlot.symm (eSlot (B.π (eSlot.symm u))))) = eSlot (B.π (eSlot.symm u))
      rw [LinearEquiv.symm_apply_apply]
      have h := congrArg (fun f => f (eSlot.symm u)) B.idem
      exact congrArg eSlot h
    have hproj' : LinearMap.range π' =
        Submodule.comap (highNu slot high' p) (LinearMap.range (highEval slot a' D1' high' p (by omega))) := by
      ext u
      simp only [LinearMap.mem_range, Submodule.mem_comap]
      constructor
      · rintro ⟨v, rfl⟩
        have hm : B.π (eSlot.symm v) ∈ LinearMap.range B.π := ⟨eSlot.symm v, rfl⟩
        rw [B.proj] at hm
        obtain ⟨x, hx⟩ := hm
        refine ⟨ePre x, ?_⟩
        rw [hE_comm, hx]
        rfl
      · rintro ⟨x', hx'⟩
        have hm : eSlot.symm u ∈ Submodule.comap (highNu (slot.restrict S) B.split.high p)
            (LinearMap.range (highEval (slot.restrict S) a B.split.D1 B.split.high p (by omega))) := by
          refine ⟨ePre.symm x', ?_⟩
          apply eQuot.injective
          rw [← hE_comm, LinearEquiv.apply_symm_apply, hx']
          rfl
        rw [← B.proj] at hm
        obtain ⟨w, hw⟩ := hm
        refine ⟨eSlot w, ?_⟩
        change eSlot (B.π (eSlot.symm (eSlot w))) = u
        rw [LinearEquiv.symm_apply_apply, hw, LinearEquiv.apply_symm_apply]
    have hsec' : (highEval slot a' D1' high' p (by omega)).comp Hlift' =
        (highNu slot high' p).comp π' := by
      apply LinearMap.ext; intro u
      change highEval slot a' D1' high' p (by omega) (ePre (B.Hlift (eSlot.symm u))) =
        highNu slot high' p (eSlot (B.π (eSlot.symm u)))
      rw [hE_comm, hnu_comm]
      have h := congrArg (fun f => f (eSlot.symm u)) B.sec
      exact congrArg eQuot h
    let actPack' : ActPack K n ι L n2 a' p ℓ hp he :=
      { μ1_p := B.actPack.μ1_p
        μ1_p1 := B.actPack.μ1_p1
        μ2 := B.actPack.μ2
        compat_p := fun f x => ⟨fun i => by
          by_cases hi : i ∈ S
          · simp only [a', extEvalFamily, hi, ↓reduceDIte]
            exact (B.actPack.compat_p f x).1 ⟨i, hi⟩
          · change (if hi' : i ∈ S then a.e ⟨i, hi'⟩ (p + 1) else 0) (B.actPack.μ1_p f x) =
              opTransport (by omega) (mulOp K n 1 p f ((if hi' : i ∈ S then a.e ⟨i, hi'⟩ p else 0) x))
            simp only [hi, ↓reduceDIte]
            change (0 : Op K n (p + 1)) = opTransport (by omega) (mulOp K n 1 p f (0 : Op K n p))
            rw [map_zero, map_zero],
          (B.actPack.compat_p f x).2⟩
        compat_p1 := fun f x => ⟨fun i => by
          by_cases hi : i ∈ S
          · simp only [a', extEvalFamily, hi, ↓reduceDIte]
            exact (B.actPack.compat_p1 f x).1 ⟨i, hi⟩
          · change (if hi' : i ∈ S then a.e ⟨i, hi'⟩ ℓ else 0) (B.actPack.μ1_p1 f x) =
              opTransport (by omega) (mulOp K n 1 (p + 1) f ((if hi' : i ∈ S then a.e ⟨i, hi'⟩ (p + 1) else 0) x))
            simp only [hi, ↓reduceDIte]
            change (0 : Op K n ℓ) = opTransport (by omega) (mulOp K n 1 (p + 1) f (0 : Op K n (p + 1)))
            rw [map_zero, map_zero],
          (B.actPack.compat_p1 f x).2⟩
        compat_2 := fun Q x => ⟨fun i => by
          by_cases hi : i ∈ S
          · simp only [a', extEvalFamily, hi, ↓reduceDIte]
            exact (B.actPack.compat_2 Q x).1 ⟨i, hi⟩
          · change (if hi' : i ∈ S then a.e ⟨i, hi'⟩ ℓ else 0) (B.actPack.μ2 Q x) =
              opTransport (by omega) (mulOp K n 2 p Q.1 ((if hi' : i ∈ S then a.e ⟨i, hi'⟩ p else 0) x))
            simp only [hi, ↓reduceDIte]
            change (0 : Op K n ℓ) = opTransport (by omega) (mulOp K n 2 p Q.1 (0 : Op K n p))
            rw [map_zero, map_zero],
          (B.actPack.compat_2 Q x).2⟩
        comm := B.actPack.comm
        deg2_eq := B.actPack.deg2_eq
        deg2_lin := B.actPack.deg2_lin }
    let resTup : ∀ d, TupleSpace K n ι d →ₗ[K] TupleSpace K n ↥S d := fun d =>
      { toFun := fun t i => t i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrec_p' : ∃ R : TupleSpace K n ι (n - p) →ₗ[K] Hom K n (n - p),
        ∀ x, R (fullTupleMap a' p (by omega) x) = targetMap a' p (by omega) x := by
      obtain ⟨R, hR⟩ := B.rec_p
      refine ⟨R.comp (resTup (n - p)), fun x => ?_⟩
      have hres : resTup (n - p) (fullTupleMap a' p (by omega) x) = fullTupleMap a p (by omega) x := by
        funext i; exact congrArg (fun m => m x) (extEvalFamily_singleMap S a i p (by omega))
      exact (congrArg R hres).trans (hR x)
    have hrec_p1' : ∃ R : TupleSpace K n ι (n - (p + 1)) →ₗ[K] Hom K n (n - (p + 1)),
        ∀ x, R (fullTupleMap a' (p + 1) (by omega) x) = targetMap a' (p + 1) (by omega) x := by
      obtain ⟨R, hR⟩ := B.rec_p1
      refine ⟨R.comp (resTup (n - (p + 1))), fun x => ?_⟩
      have hres : resTup (n - (p + 1)) (fullTupleMap a' (p + 1) (by omega) x) =
          fullTupleMap a (p + 1) (by omega) x := by
        funext i; exact congrArg (fun m => m x) (extEvalFamily_singleMap S a i (p + 1) (by omega))
      exact (congrArg R hres).trans (hR x)
    let B' : HighData K n ι L n2 slot p ℓ hp he a' :=
      { order := ord'
        split := split'
        valid_p := B.valid_p
        valid_p1 := B.valid_p1
        valid_ell := B.valid_ell
        π := π'
        Hlift := Hlift'
        idem := hidem'
        proj := hproj'
        sec := hsec'
        actPack := actPack'
        rec_p := hrec_p'
        rec_p1 := hrec_p1' }
    have hker_pi_eq : Module.finrank K (LinearMap.ker B'.π) = Module.finrank K (LinearMap.ker B.π) := by
      let eK : LinearMap.ker B.π ≃ₗ[K] LinearMap.ker B'.π :=
        { toFun := fun x => ⟨eSlot x.1, by
            change eSlot (B.π (eSlot.symm (eSlot x.1))) = 0
            rw [LinearEquiv.symm_apply_apply, x.2, map_zero]⟩
          invFun := fun y => ⟨eSlot.symm y.1, by
            apply eSlot.injective
            rw [map_zero]
            exact y.2⟩
          map_add' := fun _ _ => Subtype.ext (map_add eSlot _ _)
          map_smul' := fun c _ => Subtype.ext (map_smul eSlot c _)
          left_inv := fun x => Subtype.ext (LinearEquiv.symm_apply_apply eSlot x.1)
          right_inv := fun y => Subtype.ext (LinearEquiv.apply_symm_apply eSlot y.1) }
      exact (LinearEquiv.finrank_eq eK).symm
    have hquad_eq : highQuadImage slot high' p B'.π =
        (highQuadImage (slot.restrict S) B.split.high p B.π).map eQuot2.toLinearMap := by
      rw [highQuadImage, highQuadImage, Submodule.map_span]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨Q, hQ, u, hu, rfl⟩
        refine ⟨fun i => slot.quotMap i.1.1 (p + 2) (slot.mulPhi i.1.1 p Q (eSlot.symm u i)),
          ⟨Q, hQ, eSlot.symm u, ?_, rfl⟩, rfl⟩
        apply eSlot.injective; rw [map_zero]; exact hu
      · rintro ⟨_, ⟨Q, hQ, u, hu, rfl⟩, rfl⟩
        refine ⟨Q, hQ, eSlot u, ?_, rfl⟩
        change eSlot (B.π (eSlot.symm (eSlot u))) = 0
        rw [LinearEquiv.symm_apply_apply, hu, map_zero]
    have herr_eq : Module.finrank K (highErr slot a' B'.split.D1 B'.split.high p ℓ hp he B'.π) =
        Module.finrank K (highErr (slot.restrict S) a B.split.D1 B.split.high p ℓ hp he B.π) := by
      let Ssub : Submodule K (evalSpace K n a.tagged ℓ) :=
        LinearMap.ker (evalMap a B.split.D1 ℓ (le_of_lt he.2)) ⊓
        LinearMap.ker (targetMap a ℓ (le_of_lt he.2)) ⊓
        Submodule.comap
          (((slot.restrict S).readEval a B.split.high (p + 2) (by omega)).comp (evalSpaceCast hp.symm).toLinearMap)
          (highQuadImage (slot.restrict S) B.split.high p B.π)
      let Ssub' : Submodule K (evalSpace K n a'.tagged ℓ) :=
        LinearMap.ker (evalMap a' D1' ℓ (le_of_lt he.2)) ⊓
        LinearMap.ker (targetMap a' ℓ (le_of_lt he.2)) ⊓
        Submodule.comap
          ((slot.readEval a' high' (p + 2) (by omega)).comp (evalSpaceCast hp.symm).toLinearMap)
          (highQuadImage slot high' p B'.π)
      have hSsub_eq : Ssub' = Ssub := by
        have hkerD1 : LinearMap.ker (evalMap a' D1' ℓ (le_of_lt he.2)) =
            LinearMap.ker (evalMap a B.split.D1 ℓ (le_of_lt he.2)) :=
          extEvalFamily_ker_evalMap S a B.split.D1 ℓ (le_of_lt he.2)
        ext x
        change (x ∈ LinearMap.ker (evalMap a' D1' ℓ (le_of_lt he.2)) ∧
            x ∈ LinearMap.ker (targetMap a' ℓ (le_of_lt he.2))) ∧
            slot.readEval a' high' (p + 2) (by omega) (evalSpaceCast hp.symm x) ∈
              highQuadImage slot high' p B'.π ↔
          (x ∈ LinearMap.ker (evalMap a B.split.D1 ℓ (le_of_lt he.2)) ∧
            x ∈ LinearMap.ker (targetMap a ℓ (le_of_lt he.2))) ∧
            (slot.restrict S).readEval a B.split.high (p + 2) (by omega) (evalSpaceCast hp.symm x) ∈
              highQuadImage (slot.restrict S) B.split.high p B.π
        have hread : slot.readEval a' high' (p + 2) (by omega) (evalSpaceCast hp.symm x) =
            eQuot2 ((slot.restrict S).readEval a B.split.high (p + 2) (by omega) (evalSpaceCast hp.symm x)) := by
          funext i
          have hS : i.1 ∈ S := (eHi.symm i).1.2
          change slot.readMap i.1 (p + 2) (by omega) (a'.e i.1 (p + 2) (evalSpaceCast hp.symm x)) = _
          simp only [a', extEvalFamily, hS, ↓reduceDIte]
          rfl
        rw [hkerD1, hquad_eq, hread]
        simp only [Submodule.mem_map]
        exact ⟨fun ⟨h1, ⟨y, hy, hEq⟩⟩ => ⟨h1, eQuot2.injective hEq ▸ hy⟩,
          fun ⟨h1, hy⟩ => ⟨h1, _, hy, rfl⟩⟩
      have hSsub_equiv : ↥Ssub' ≃ₗ[K] ↥Ssub :=
        { toFun := fun x => ⟨x.1, hSsub_eq ▸ x.2⟩
          invFun := fun x => ⟨x.1, hSsub_eq.symm ▸ x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hker_equiv :
          LinearMap.ker ((fullTupleMap a' ℓ (le_of_lt he.2)).domRestrict Ssub') ≃ₗ[K]
          LinearMap.ker ((fullTupleMap a ℓ (le_of_lt he.2)).domRestrict Ssub) :=
        { toFun := fun ⟨⟨x, hx⟩, hkx⟩ => ⟨⟨x, hSsub_eq ▸ hx⟩, by
            change fullTupleMap a ℓ (le_of_lt he.2) x = 0
            funext i
            have hx' := congrFun hkx i.1
            change singleMap a' i.1 ℓ (le_of_lt he.2) x = 0 at hx'
            rwa [extEvalFamily_singleMap] at hx'⟩
          invFun := fun ⟨⟨x, hx⟩, hkx⟩ => ⟨⟨x, hSsub_eq.symm ▸ hx⟩, by
            change fullTupleMap a' ℓ (le_of_lt he.2) x = 0
            funext y
            change singleMap a' y ℓ (le_of_lt he.2) x = 0
            by_cases hy : y ∈ S
            · rw [extEvalFamily_singleMap S a ⟨y, hy⟩]
              exact congrFun hkx ⟨y, hy⟩
            · rw [extEvalFamily_singleMap_notMem S a hy]; rfl⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hmap1 : highErr slot a' B'.split.D1 B'.split.high p ℓ hp he B'.π =
          LinearMap.range ((fullTupleMap a' ℓ (le_of_lt he.2)).domRestrict Ssub') := by
        ext y
        simp only [highErr, Submodule.mem_map, LinearMap.mem_range]
        exact ⟨fun ⟨x, hx, hEq⟩ => ⟨⟨x, hx⟩, hEq⟩, fun ⟨⟨x, hx⟩, hEq⟩ => ⟨x, hx, hEq⟩⟩
      have hmap2 : highErr (slot.restrict S) a B.split.D1 B.split.high p ℓ hp he B.π =
          LinearMap.range ((fullTupleMap a ℓ (le_of_lt he.2)).domRestrict Ssub) := by
        ext y
        simp only [highErr, Submodule.mem_map, LinearMap.mem_range]
        exact ⟨fun ⟨x, hx, hEq⟩ => ⟨⟨x, hx⟩, hEq⟩, fun ⟨⟨x, hx⟩, hEq⟩ => ⟨x, hx, hEq⟩⟩
      rw [hmap1, hmap2]
      have h1 := LinearMap.finrank_range_add_finrank_ker ((fullTupleMap a' ℓ (le_of_lt he.2)).domRestrict Ssub')
      have h2 := LinearMap.finrank_range_add_finrank_ker ((fullTupleMap a ℓ (le_of_lt he.2)).domRestrict Ssub)
      have hS_eq := LinearEquiv.finrank_eq hSsub_equiv
      have hK_eq := LinearEquiv.finrank_eq hker_equiv
      omega
    have hmiss' : ∀ i ∈ B'.split.high, (∀ t, L i t ≠ 0) ∧ ¬ slot.FullAt (L i) := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨x, hx, rfl⟩
      exact hmiss x hx
    have hq' : q = kRank a' Finset.univ ℓ (le_of_lt he.2) -
        kRank a' (B'.split.D1 ∪ B'.split.H) ℓ (le_of_lt he.2) := by
      have hu : B'.split.D1 ∪ B'.split.H = (B.split.D1 ∪ B.split.H).map emb := by
        change B.split.D1.map emb ∪ B.split.H.map emb = _; rw [Finset.map_union]
      rw [hu, extEvalFamily_kRank_univ, (extEvalFamily_ranks S a (B.split.D1 ∪ B.split.H) ℓ (le_of_lt he.2)).2.1]
      exact hq
    have hθ' : θ = ∑ i ∈ B'.split.H,
        min (vInc a' (B'.order.beforeEl i) i p (by omega))
            (Cbin n p - vInc a' (B'.order.beforeEl i) i p (by omega)) := by
      change θ = ∑ i ∈ B.split.H.map emb, _
      rw [Finset.sum_map, hθ]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      change _ = min (vInc a' (ord'.beforeEl x.1) x.1 p (by omega))
        (Cbin n p - vInc a' (ord'.beforeEl x.1) x.1 p (by omega))
      rw [hbefore x, (extEvalFamily_inc S a (B.order.beforeEl x) x p (by omega)).1]
    have hψ' : ψ = ∑ i ∈ B'.split.H,
        min (bInc a' (B'.order.beforeEl i) i p (by omega))
            (Cbin n p - bInc a' (B'.order.beforeEl i) i p (by omega)) := by
      change ψ = ∑ i ∈ B.split.H.map emb, _
      rw [Finset.sum_map, hψ]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      change _ = min (bInc a' (ord'.beforeEl x.1) x.1 p (by omega))
        (Cbin n p - bInc a' (ord'.beforeEl x.1) x.1 p (by omega))
      rw [hbefore x, (extEvalFamily_inc S a (B.order.beforeEl x) x p (by omega)).2]
    have hlo' : lowSum = ∑ i ∈ B'.split.low, bInc a' (B'.order.beforeEl i) i ℓ (le_of_lt he.2) := by
      change lowSum = ∑ i ∈ B.split.low.map emb, _
      rw [Finset.sum_map, hlo]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      change _ = bInc a' (ord'.beforeEl x.1) x.1 ℓ (le_of_lt he.2)
      rw [hbefore x, (extEvalFamily_inc S a (B.order.beforeEl x) x ℓ (le_of_lt he.2)).2]
    have hres := hooks.markGap_apply p ℓ hp he a' B' bs q θ ψ lowSum Λ hmiss' hq' hθ' hψ' hlo' hΛ
      (by rwa [hker_pi_eq]) (by rwa [herr_eq])
    have hR1 : RRank a' B'.split.D1 p (by omega) = RRank a B.split.D1 p (by omega) :=
      (extEvalFamily_ranks S a B.split.D1 p (by omega)).2.2.2
    have hR2 : RRank a' (B'.split.D1 ∪ B'.split.H) p (by omega) =
        RRank a (B.split.D1 ∪ B.split.H) p (by omega) := by
      have hu : B'.split.D1 ∪ B'.split.H = (B.split.D1 ∪ B.split.H).map emb := by
        change B.split.D1.map emb ∪ B.split.H.map emb = _; rw [Finset.map_union]
      rw [hu]
      exact (extEvalFamily_ranks S a (B.split.D1 ∪ B.split.H) p (by omega)).2.2.2
    rw [hR1, hR2] at hres
    exact hres

/-! ### Helper degree bounds independent of `NumericT` witness choice -/

theorem lastSrc_le_n (n : ℕ) (n3 : 3 ≤ n) (α : ArmT) : lastSrc n α ≤ n := by
  unfold lastSrc endDeg midR
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> cases α <;> simp [h] <;> omega

theorem headDeg_le_n (n : ℕ) (n3 : 3 ≤ n) (α : ArmT) : headDeg n α ≤ n := by
  have h1 := alignUp_le (midR n - uRad n) (endDeg n α)
  unfold headDeg midR at *
  omega

/-! ### Contract 24/25: `lowerT` (Zero-tolerant length lower bound and zero elimination at equality) -/

/-- Contract 24/25: `lowerT`. For any first-derivative cover `L` (zero parents allowed),
restricts to the nonzero support via `chooseLift` + `deleteZeroT`, constructs a `TRun`, and
applies `budget28` to prove `G n ≤ |ι|` and that no zero parent occurs when `|ι| = G n`. -/
theorem lowerT (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n)
    (plan : UpstreamNumericPlan) (n3 : 3 ≤ n)
    (num : NumericT plan n) (cov : T0 K n ι L (by omega))
    (slot : SlotHooks K n ι L (by omega))
    (hooks : GrowthAndMarkHooks K n ι L (by omega) plan slot) :
    G n ≤ Fintype.card ι ∧ (Fintype.card ι = G n → ∀ i : ι, ∀ t : Fin n, L i t ≠ 0) := by
  classical
  obtain ⟨dLift⟩ := chooseLift K n ι L n3 cov
  let S : Finset ι := Finset.univ.filter (fun i => term K n (L i) ≠ 0)
  let LS : ↥S → Parent K n := fun i => L i.1
  have hdel := deleteZeroT K n ι L n3 dLift
  let dS : GridLift K n ↥S LS := ⟨fun i g => dLift.d i.1 g, hdel.2.1⟩
  have hnzS : ∀ i : ↥S, ∀ t : Fin n, LS i t ≠ 0 := fun i => hdel.2.2.1 i.1 i.2
  let slotS := slot.restrict S
  let hooksS := hooks.restrict S
  let US := mkTRun K n ↥S LS plan n3 slotS dS num hnzS
  have hbud := budget28 K n ↥S LS plan n3 slotS dS hooksS US
  have hgaps := gaps25 K n ↥S LS plan n3 slotS dS hooksS US
  -- Every term on the RHS of `budget28` is `≤ 0`
  have hX_coef : 0 < 1 - (2 : ℝ) ^ (-(n : ℝ) / 20000) := by
    have hlt : (2 : ℝ) ^ (-(n : ℝ) / 20000) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n3
        linarith)
    rw [Real.rpow_zero] at hlt
    linarith
  have hkappa_coef : 0 < 1 - 2 * (n : ℝ) ^ (-(4 : ℝ)) := by
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n3
    have hpow : (n : ℝ) ^ (-(4 : ℝ)) = ((n : ℝ) ^ (4 : ℕ))⁻¹ := by
      rw [Real.rpow_neg (Nat.cast_nonneg n), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hpow, inv_eq_one_div]
    have h81 : (81 : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
      have h4 : (3 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hn_ge3 4
      norm_num at h4
      exact h4
    have hle : 2 * (1 / (n : ℝ) ^ (4 : ℕ)) ≤ 2 / 81 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hE_nn : 0 ≤ US.E_tr := by
    have hL_nn : 0 ≤ US.LambdaArm .ordArm + US.LambdaArm .tagArm := by
      unfold TRun.LambdaArm; positivity
    exact le_trans (mul_nonneg (le_of_lt (Real.exp_pos _)) hL_nn) hgaps.2.1
  have hD_early_nn : 0 ≤ D_early US := D_early_nonneg US
  have hD_start_nn : 0 ≤ D_start US := D_start_nonneg US
  have hX_nn : 0 ≤ (1 - (2 : ℝ) ^ (-(n : ℝ) / 20000)) * (US.X.card : ℝ) :=
    mul_nonneg (le_of_lt hX_coef) (Nat.cast_nonneg _)
  have hS0_nn : 0 ≤ (US.S0.card : ℝ) / 2 := by positivity
  have hV_nn : 0 ≤ (US.V.card : ℝ) / 4 := by positivity
  have hkap_nn : 0 ≤ (1 - 2 * (n : ℝ) ^ (-(4 : ℝ))) *
      (((US.kappaArm .ordArm + US.kappaArm .tagArm : ℕ) : ℝ) / (endDim n : ℝ)) :=
    mul_nonneg (le_of_lt hkappa_coef) (by positivity)
  have hG_le_S_R : (G n : ℝ) ≤ (Fintype.card ↥S : ℝ) := by linarith
  have hG_le_S : G n ≤ S.card := by
    rw [Fintype.card_coe] at hG_le_S_R
    exact_mod_cast hG_le_S_R
  have hS_le : S.card ≤ Fintype.card ι := hdel.2.2.2
  refine ⟨le_trans hG_le_S hS_le, fun hlen => ?_⟩
  have hcard_eq : S.card = (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]; omega
  have hS_univ : S = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by omega)
  intro i
  exact hdel.2.2.1 i (by change i ∈ S; rw [hS_univ]; exact Finset.mem_univ i)

/-! ### Contract 25/25: `handoffT` (Exact equality-case handoff to `F4_T`) -/

/-- Contract 25/25: `handoffT`. At minimal length `|ι| = G n`, extracts the full-slot block `D`,
proves `R^0_{p₀}(D) = 0`, `FirstEq L D (ℓ₀ % 2)` across every enumeration `τ : Fin D.card ≃ ↥D`,
the band-entrance equality `k^0_{s₀}(M) = k^0_{s₀}(D)`, and nonvanishing of all linear forms. -/
theorem handoffT (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n)
    (plan : UpstreamNumericPlan) (n3 : 3 ≤ n)
    (dLift : GridLift K n ι L) (num : NumericT plan n)
    (len : Fintype.card ι = G n) (cov : T0 K n ι L (by omega))
    (slot : SlotHooks K n ι L (by omega))
    (hooks : GrowthAndMarkHooks K n ι L (by omega) plan slot) :
    ∃ D : Finset ι,
      (∀ i ∈ D, slot.FullAt (L i)) ∧
      RRank (ordinary K n ι L (by omega)) D (lastSrc n .ordArm) (lastSrc_le_n n n3 .ordArm) = 0 ∧
      FirstEq K n ι L (by omega) D (endDeg n .ordArm % 2) (by omega) ∧
      kRank (ordinary K n ι L (by omega)) Finset.univ (headDeg n .ordArm) (headDeg_le_n n n3 .ordArm) =
        kRank (ordinary K n ι L (by omega)) D (headDeg n .ordArm) (headDeg_le_n n n3 .ordArm) ∧
      (∀ i : ι, ∀ t : Fin n, L i t ≠ 0) := by
  have hnz : ∀ i : ι, ∀ t : Fin n, L i t ≠ 0 :=
    (lowerT K n ι L plan n3 num cov slot hooks).2 len
  let U := mkTRun K n ι L plan n3 slot dLift num hnz
  -- Shared vanishing lemma for any `TRun` at equal length `|ι| = G n`
  have hvanish : ∀ (V : TRun K n ι L plan n3 slot dLift),
      V.X = ∅ ∧ V.S0 = ∅ ∧ V.V = ∅ ∧ D_early V = 0 ∧ D_start V = 0 ∧ V.E_tr = 0 := by
    intro V
    have hbud := budget28 K n ι L plan n3 slot dLift hooks V
    have hgaps := gaps25 K n ι L plan n3 slot dLift hooks V
    rw [len, sub_self] at hbud
    have hX_coef : 0 < 1 - (2 : ℝ) ^ (-(n : ℝ) / 20000) := by
      have hlt : (2 : ℝ) ^ (-(n : ℝ) / 20000) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n3
          linarith)
      rw [Real.rpow_zero] at hlt
      linarith
    have hkappa_coef : 0 < 1 - 2 * (n : ℝ) ^ (-(4 : ℝ)) := by
      have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n3
      have hpow : (n : ℝ) ^ (-(4 : ℝ)) = ((n : ℝ) ^ (4 : ℕ))⁻¹ := by
        rw [Real.rpow_neg (Nat.cast_nonneg n), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      rw [hpow, inv_eq_one_div]
      have h81 : (81 : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
        have h4 : (3 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hn_ge3 4
        norm_num at h4
        exact h4
      have hle : 2 * (1 / (n : ℝ) ^ (4 : ℕ)) ≤ 2 / 81 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hE_nn : 0 ≤ V.E_tr := by
      have hL_nn : 0 ≤ V.LambdaArm .ordArm + V.LambdaArm .tagArm := by
        unfold TRun.LambdaArm; positivity
      exact le_trans (mul_nonneg (le_of_lt (Real.exp_pos _)) hL_nn) hgaps.2.1
    have hDe_nn : 0 ≤ D_early V := D_early_nonneg V
    have hDs_nn : 0 ≤ D_start V := D_start_nonneg V
    have hX_nn : 0 ≤ (1 - (2 : ℝ) ^ (-(n : ℝ) / 20000)) * (V.X.card : ℝ) :=
      mul_nonneg (le_of_lt hX_coef) (Nat.cast_nonneg _)
    have hS0_nn : 0 ≤ (V.S0.card : ℝ) / 2 := by positivity
    have hV_nn : 0 ≤ (V.V.card : ℝ) / 4 := by positivity
    have hkap_nn : 0 ≤ (1 - 2 * (n : ℝ) ^ (-(4 : ℝ))) *
        (((V.kappaArm .ordArm + V.kappaArm .tagArm : ℕ) : ℝ) / (endDim n : ℝ)) :=
      mul_nonneg (le_of_lt hkappa_coef) (by positivity)
    have hX0R : (1 - (2 : ℝ) ^ (-(n : ℝ) / 20000)) * (V.X.card : ℝ) = 0 := by linarith
    have hXcard : V.X.card = 0 := by
      have : (V.X.card : ℝ) = 0 := (mul_eq_zero.mp hX0R).resolve_left (ne_of_gt hX_coef)
      exact_mod_cast this
    have hS0card : V.S0.card = 0 := by
      have : (V.S0.card : ℝ) = 0 := by linarith
      exact_mod_cast this
    have hVcard : V.V.card = 0 := by
      have : (V.V.card : ℝ) = 0 := by linarith
      exact_mod_cast this
    exact ⟨Finset.card_eq_zero.mp hXcard, Finset.card_eq_zero.mp hS0card,
      Finset.card_eq_zero.mp hVcard, by linarith, by linarith, by linarith⟩
  obtain ⟨hX_e, hS0_e, hV_e, _, hDs_0, hE_0⟩ := hvanish U
  have hD1_eq : U.D1 = U.D := by unfold TRun.D1; rw [hX_e, Finset.empty_union]
  have hA1_eq : U.A1 = Finset.univ := by
    have hu := U.Cset_union_V
    unfold TRun.Cset at hu
    rw [hS0_e, hV_e, Finset.union_empty, Finset.union_empty] at hu
    exact hu
  have hq0 : U.qArm .ordArm = 0 := by unfold TRun.qArm; rw [hA1_eq, Nat.sub_self]
  -- 1. `R^0_{p₀}(D) = 0` from `E_tr = 0` and `gaps25`
  have hR0 : RRank (ordinary K n ι L (by omega)) U.D (lastSrc n .ordArm) (lastSrc_le_n n n3 .ordArm) = 0 := by
    have hgaps := gaps25 K n ι L plan n3 slot dLift hooks U
    have hL0_nn : 0 ≤ U.LambdaArm .ordArm := by unfold TRun.LambdaArm; positivity
    have hL1_nn : 0 ≤ U.LambdaArm .tagArm := by unfold TRun.LambdaArm; positivity
    have hE := hgaps.2.1
    rw [hE_0] at hE
    have hsum_le : U.LambdaArm .ordArm + U.LambdaArm .tagArm ≤ 0 :=
      nonpos_of_mul_nonpos_right hE (Real.exp_pos _)
    have hL0_zero : U.LambdaArm .ordArm = 0 := by linarith
    have hgap0 := hgaps.2.2.1 .ordArm
    rw [hD1_eq, hL0_zero, hq0] at hgap0
    simp only [Nat.cast_zero, zero_div, add_zero, mul_zero] at hgap0
    have hd_pos : (0 : ℝ) < (endDim n : ℝ) := by exact_mod_cast U.window.mass.1
    have hR_le0 : (RRank (U.families .ordArm) U.D (lastSrc n .ordArm) (U.last_le .ordArm) : ℝ) ≤ 0 :=
      (div_nonpos_iff.mp hgap0).resolve_left (fun h => not_lt_of_ge h.2 hd_pos) |>.1
    have hR_nat : RRank (U.families .ordArm) U.D (lastSrc n .ordArm) (U.last_le .ordArm) = 0 := by
      have : (RRank (U.families .ordArm) U.D (lastSrc n .ordArm) (U.last_le .ordArm) : ℝ) = 0 :=
        le_antisymm hR_le0 (Nat.cast_nonneg _)
      exact_mod_cast this
    exact hR_nat
  -- 2. `k^0_{s₀}(M) = k^0_{s₀}(D)` from `D_start U = 0`
  have hk_start :
      kRank (ordinary K n ι L (by omega)) Finset.univ (headDeg n .ordArm) (headDeg_le_n n n3 .ordArm) =
      kRank (ordinary K n ι L (by omega)) U.D (headDeg n .ordArm) (headDeg_le_n n n3 .ordArm) := by
    have hterm_nn : ∀ α : ArmT,
        0 ≤ ((kRank (U.families α) U.A1 (headDeg n α) (U.head_le α) : ℝ) -
          (kRank (U.families α) U.D1 (headDeg n α) (U.head_le α) : ℝ)) /
          (Cbin n (headDeg n α) : ℝ) := fun α => by
      have hm : kRank (U.families α) U.D1 (headDeg n α) (U.head_le α) ≤
          kRank (U.families α) U.A1 (headDeg n α) (U.head_le α) :=
        (ranks_mono (U.families α) (Finset.subset_union_left (s₁ := U.D1) (s₂ := U.H))
          (headDeg n α) (U.head_le α)).2.1
      have hmR : (kRank (U.families α) U.D1 (headDeg n α) (U.head_le α) : ℝ) ≤
          (kRank (U.families α) U.A1 (headDeg n α) (U.head_le α) : ℝ) := by exact_mod_cast hm
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    unfold D_start at hDs_0
    rw [sum_armT] at hDs_0
    have h0_zero : ((kRank (U.families .ordArm) U.A1 (headDeg n .ordArm) (U.head_le .ordArm) : ℝ) -
        (kRank (U.families .ordArm) U.D1 (headDeg n .ordArm) (U.head_le .ordArm) : ℝ)) /
        (Cbin n (headDeg n .ordArm) : ℝ) = 0 := by
      linarith [hterm_nn .ordArm, hterm_nn .tagArm]
    have hCs_pos : (0 : ℝ) < (Cbin n (headDeg n .ordArm) : ℝ) := by
      exact_mod_cast Nat.choose_pos (U.head_le .ordArm)
    have hnum0 : (kRank (U.families .ordArm) U.A1 (headDeg n .ordArm) (U.head_le .ordArm) : ℝ) -
        (kRank (U.families .ordArm) U.D1 (headDeg n .ordArm) (U.head_le .ordArm) : ℝ) = 0 :=
      (div_eq_zero_iff.mp h0_zero).resolve_right (ne_of_gt hCs_pos)
    have heqR : (kRank (U.families .ordArm) Finset.univ (headDeg n .ordArm) (U.head_le .ordArm) : ℝ) =
        (kRank (U.families .ordArm) U.D (headDeg n .ordArm) (U.head_le .ordArm) : ℝ) := by
      rw [hA1_eq, hD1_eq] at hnum0
      linarith
    exact_mod_cast heqR
  -- 3. `FirstEq K n ι L _ U.D (endDeg n .ordArm % 2) _` across every `τ : Fin U.D.card ≃ ↥U.D`
  have hfirst : FirstEq K n ι L (by omega) U.D (endDeg n .ordArm % 2) (by omega) := by
    intro τ t
    obtain ⟨Uτ, hUτ_D, hUτ_ord⟩ :=
      mkTRunWithDEnum K n ι L plan n3 slot dLift num hnz U.D U.mem_D τ
    have hDe0 : D_early Uτ = 0 := (hvanish Uτ).2.2.2.1
    set j₀ := endDeg n .ordArm % 2
    have hj₀_mem : j₀ ∈ earlySources n .ordArm := by
      have hl := Uτ.window.last .ordArm
      have hn10 : 10 ≤ n := by omega
      have htcut_ge2 : 2 ≤ tCut n := by unfold tCut; omega
      have hcut_ge2 : 2 ≤ cutDeg n .ordArm := le_trans htcut_ge2 (alignUp_le _ _).1
      have hcut_le_end : cutDeg n .ordArm ≤ endDeg n .ordArm :=
        le_trans (Uτ.window.cut.2.2.2 .ordArm)
          (le_trans (Uτ.window.heads .ordArm).2.1 (Uτ.window.heads .ordArm).2.2.1)
      unfold earlySources armSources
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
    have harm_nn : ∀ α : ArmT, ∀ j ∈ (earlySources n α).attach,
        0 ≤ alongSum (fun E i => Uτ.gInc α E i j.1 (Uτ.arm_add2_le α (Finset.mem_filter.mp j.2).1))
          ∅ (Uτ.π.inducedList Uτ.D) := by
      intro α j _
      have hj_arm := (Finset.mem_filter.mp j.2).1
      have hj_spec := Finset.mem_filter.mp hj_arm
      have hj_lt : j.1 < endDeg n α := Finset.mem_range.mp hj_spec.1
      have hval2 : (Uτ.families α).valid (j.1 + 2) := by
        cases α with
        | ordArm => change j.1 + 2 ≤ n; exact Uτ.arm_add2_le .ordArm hj_arm
        | tagArm => change 1 ≤ j.1 + 2 ∧ j.1 + 2 ≤ n; exact ⟨by omega, Uτ.arm_add2_le .tagArm hj_arm⟩
      exact (telescope26 K n ι L plan n3 slot dLift Uτ α j.1 ⟨by omega, hj_spec.2⟩
        ∅ (Uτ.π.inducedList Uτ.D) (Uτ.π.inducedList_nodup Uτ.D) (Finset.disjoint_empty_left _)
        ⟨Uτ.arm_valid α hj_arm, hval2⟩).2
        (fun i hi => ((Uτ.mem_D i).mp ((Uτ.π.mem_inducedList Uτ.D i).mp hi)).2)
    have hord_sum0 :
        (∑ j ∈ (earlySources n .ordArm).attach,
          alongSum (fun E i => Uτ.gInc .ordArm E i j.1 (Uτ.arm_add2_le .ordArm (Finset.mem_filter.mp j.2).1))
            ∅ (Uτ.π.inducedList Uτ.D)) = 0 := by
      unfold D_early at hDe0
      rw [sum_armT] at hDe0
      have h0_nn : 0 ≤ ∑ j ∈ (earlySources n .ordArm).attach,
          alongSum (fun E i => Uτ.gInc .ordArm E i j.1 (Uτ.arm_add2_le .ordArm (Finset.mem_filter.mp j.2).1))
            ∅ (Uτ.π.inducedList Uτ.D) := Finset.sum_nonneg (harm_nn .ordArm)
      have h1_nn : 0 ≤ ∑ j ∈ (earlySources n .tagArm).attach,
          alongSum (fun E i => Uτ.gInc .tagArm E i j.1 (Uτ.arm_add2_le .tagArm (Finset.mem_filter.mp j.2).1))
            ∅ (Uτ.π.inducedList Uτ.D) := Finset.sum_nonneg (harm_nn .tagArm)
      linarith
    let gEarly : ℕ → ℝ := fun j =>
      if hj : j ∈ earlySources n .ordArm then
        alongSum (fun E i => Uτ.gInc .ordArm E i j (Uτ.arm_add2_le .ordArm (Finset.mem_filter.mp hj).1))
          ∅ (Uτ.π.inducedList Uτ.D)
      else 0
    have hgEarly_nn : ∀ j ∈ earlySources n .ordArm, 0 ≤ gEarly j := fun j hj => by
      simp only [gEarly, hj, ↓reduceDIte]
      exact harm_nn .ordArm ⟨j, hj⟩ (Finset.mem_attach _ _)
    have hgEarly_sum0 : ∑ j ∈ earlySources n .ordArm, gEarly j = 0 := by
      rw [← Finset.sum_attach (earlySources n .ordArm) gEarly]
      have hcongr : (∑ j ∈ (earlySources n .ordArm).attach, gEarly j.1) =
          ∑ j ∈ (earlySources n .ordArm).attach,
            alongSum (fun E i => Uτ.gInc .ordArm E i j.1 (Uτ.arm_add2_le .ordArm (Finset.mem_filter.mp j.2).1))
              ∅ (Uτ.π.inducedList Uτ.D) :=
        Finset.sum_congr rfl (fun j _ => by simp only [gEarly, j.2, ↓reduceDIte])
      rw [hcongr]
      exact hord_sum0
    have halong0 :
        alongSum (fun E i => Uτ.gInc .ordArm E i j₀ (by omega)) ∅ (Uτ.π.inducedList U.D) = 0 := by
      have hge0 : 0 ≤ gEarly j₀ := hgEarly_nn j₀ hj₀_mem
      have hle0 : gEarly j₀ ≤ 0 := by
        rw [← hgEarly_sum0]
        exact Finset.single_le_sum hgEarly_nn hj₀_mem
      have heq0 : gEarly j₀ = 0 := le_antisymm hle0 hge0
      simp only [gEarly, hj₀_mem, ↓reduceDIte] at heq0
      rw [hUτ_D] at heq0
      exact heq0
    rw [alongSum_inducedList_D_of_equiv Uτ.π U.D τ hUτ_ord] at halong0
    have hstep_nn : ∀ s : Fin U.D.card,
        0 ≤ Uτ.gInc .ordArm (beforeOfEquiv τ s) (τ s).1 j₀ (by omega) := by
      intro s
      have hnot : (τ s).1 ∉ beforeOfEquiv τ s := by
        intro hm
        rcases (mem_beforeOfEquiv_iff τ s (τ s).1).mp hm with ⟨a, halt, hEq⟩
        have haeq : a = s := τ.injective (Subtype.ext hEq)
        exact lt_irrefl _ (haeq ▸ halt)
      have hfull : slot.FullAt (L (τ s).1) := ((U.mem_D (τ s).1).mp (τ s).2).2
      have hds := slot.FullAt_doubleShadow (ordinary K n ι L (by omega)) (beforeOfEquiv τ s)
        (τ s).1 hnot hfull j₀ (by omega) (by change j₀ ≤ n; omega) (by change j₀ + 2 ≤ n; omega)
      have hC0_pos : (0 : ℝ) < (Cbin n j₀ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j₀ ≤ n)
      have hC2_pos : (0 : ℝ) < (Cbin n (j₀ + 2) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j₀ + 2 ≤ n)
      have hdsR : (Cbin n (j₀ + 2) : ℝ) *
          (vInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ s) (τ s).1 j₀ (by omega) : ℝ) ≤
          (Cbin n j₀ : ℝ) *
          (bInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ s) (τ s).1 (j₀ + 2) (by omega) : ℝ) := by
        exact_mod_cast hds
      unfold TRun.gInc TRun.families armFamily
      have hdiv : (vInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ s) (τ s).1 j₀ (by omega) : ℝ) /
          (Cbin n j₀ : ℝ) ≤
          (bInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ s) (τ s).1 (j₀ + 2) (by omega) : ℝ) /
          (Cbin n (j₀ + 2) : ℝ) := by
        rw [div_le_div_iff₀ hC0_pos hC2_pos]
        linarith
      linarith
    have ht_zero : Uτ.gInc .ordArm (beforeOfEquiv τ t) (τ t).1 j₀ (by omega) = 0 := by
      have hge0 := hstep_nn t
      have hle0 : Uτ.gInc .ordArm (beforeOfEquiv τ t) (τ t).1 j₀ (by omega) ≤ 0 := by
        rw [← halong0]
        exact Finset.single_le_sum (fun s _ => hstep_nn s) (Finset.mem_univ t)
      exact le_antisymm hle0 hge0
    unfold TRun.gInc TRun.families armFamily at ht_zero
    have hC0_pos : (0 : ℝ) < (Cbin n j₀ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j₀ ≤ n)
    have hC2_pos : (0 : ℝ) < (Cbin n (j₀ + 2) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j₀ + 2 ≤ n)
    have hdiv_eq :
        (bInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ t) (τ t).1 (j₀ + 2) (by omega) : ℝ) /
          (Cbin n (j₀ + 2) : ℝ) =
        (vInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ t) (τ t).1 j₀ (by omega) : ℝ) /
          (Cbin n j₀ : ℝ) := by linarith
    rw [div_eq_div_iff (ne_of_gt hC2_pos) (ne_of_gt hC0_pos)] at hdiv_eq
    have hmul_R :
        (Cbin n j₀ : ℝ) *
          (bInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ t) (τ t).1 (j₀ + 2) (by omega) : ℝ) =
        (Cbin n (j₀ + 2) : ℝ) *
          (vInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ t) (τ t).1 j₀ (by omega) : ℝ) := by
      linarith
    exact_mod_cast hmul_R
  exact ⟨U.D, fun i hi => ((U.mem_D i).mp hi).2, hR0, hfirst, hk_start, hnz⟩

end PermExit1P3C

end
