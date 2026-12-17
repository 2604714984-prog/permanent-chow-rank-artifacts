module

public import PermExit1P2.Maximizer
public import PermExit1P2.Sampling

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

open Module Submodule
universe u
variable {K : Type u} [Field K] {n : ℕ}

theorem spanInsert (L : Parent K n) (R : Finset (Fin n)) (i : Fin n) :
    slotSpan L (insert i R) = span K {L i} ⊔ slotSpan L R := by
  unfold slotSpan
  rw [coe_insert, Set.image_insert_eq,span_insert]

theorem nullityNonneg (L : Parent K n) (S : Finset (Fin n)) : 0 ≤ nullity L S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    unfold nullity slotSpan
    rw [coe_empty, Set.image_empty, span_empty]
    simp [dim]
  | @insert i S hi ih =>
    have e : dim (span K {L i}) ≤ 1 := by
      by_cases h : L i = 0
      · rw [h,span_zero_singleton]; simp [dim]
      · simp [dim,finrank_span_singleton h]
    have a : dim (span K {L i} ⊔ slotSpan L S) ≤ dim (span K {L i}) + dim (slotSpan L S) := by
      unfold dim
      exact_mod_cast (Nat.le.intro (finrank_sup_add_finrank_inf_eq (span K {L i}) (slotSpan L S)))
    unfold nullity at *
    rw [spanInsert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith

theorem pairNullity (L : Parent K n) (S : Finset (Fin n)) (i j : Fin n)
    (hi : i ∉ S) (hj : j ∉ S) (hne : j ≠ i) :
    nullity L (insert i S)+nullity L (insert j S) ≤
      nullity L S+nullity L (insert i (insert j S)) := by
  have h : slotSpan L S ≤ slotSpan L (insert i S) ⊓ slotSpan L (insert j S) := by
    rw [spanInsert,spanInsert]
    exact le_inf le_sup_right le_sup_right
  have e : slotSpan L (insert i (insert j S)) =
      slotSpan L (insert i S) ⊔ slotSpan L (insert j S) := by
    simp only [spanInsert]
    ac_rfl
  have a := dim_mono h
  have b : dim (slotSpan L (insert i S) ⊔ slotSpan L (insert j S))+
      dim (slotSpan L (insert i S) ⊓ slotSpan L (insert j S)) =
      dim (slotSpan L (insert i S)) + dim (slotSpan L (insert j S)) := by
    unfold dim
    exact_mod_cast finrank_sup_add_finrank_inf_eq _ _
  unfold nullity
  rw [e,card_insert_of_notMem (show i ∉ insert j S by simp [hne.symm,hi]),
    card_insert_of_notMem hi,card_insert_of_notMem hj]
  push_cast
  linarith

def totalMean (L : Parent K n) (R : Finset (Fin n)) :=
  fixedMean Rᶜ (fun T => nullity L (R ∪ T))

def defectMean (L : Parent K n) (R : Finset (Fin n)) (k : ℕ) :=
  totalMean L R k - nullity L R

theorem defectConvex (L : Parent K n) (R : Finset (Fin n)) :
    DiscreteConvex Rᶜ.card (defectMean L R) ∧ defectMean L R 0 = 0 := by
  have h : SuperPairs Rᶜ (fun T => nullity L (R ∪ T)) := by
    intro T _ i hi ni j hj nj hne
    simp only [union_insert]
    exact pairNullity L _ i j (by simp [mem_compl.mp hi,ni]) (by simp [mem_compl.mp hj,nj]) hne
  constructor
  · intro k hk
    unfold defectMean totalMean
    linarith [fixedConvex _ _ h k hk]
  · simp [defectMean,totalMean,fixedMean]

def zeroSites (L : Parent K n) (R : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Rᶜ.filter (fun i => L i ∈ slotSpan L R)

theorem zeroSiteCount (L : Parent K n) (R : Finset (Fin n)) (hne : 0 < Rᶜ.card) :
    ((zeroSites L R).card:ℝ) ≤ Rᶜ.card*defectMean L R 1 := by
  classical
  let F := fun i => nullity L (R ∪ {i}) - nullity L R
  have a : ∀ i ∈ Rᶜ, 0 ≤ F i := by
    intro i hi
    have hn := mem_compl.mp hi
    dsimp only [F,nullity]
    rw [union_singleton,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,spanInsert]
    have e := finrank_sup_add_finrank_inf_eq (span K {L i}) (slotSpan L R)
    have b : finrank K (span K {L i}) ≤ 1 := by
      by_cases h : L i = 0
      · rw [h,span_zero_singleton]; simp
      · rw [finrank_span_singleton h]
    have g : dim (span K {L i} ⊔ slotSpan L R) ≤ 1+dim (slotSpan L R) := by
      unfold dim
      exact_mod_cast (show finrank K ↥(span K {L i} ⊔ slotSpan L R) ≤ 1+finrank K (slotSpan L R) by omega)
    linarith
  have e : ∀ i ∈ zeroSites L R, F i = 1 := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    dsimp only [F,nullity]
    rw [union_singleton,card_insert_of_notMem (mem_compl.mp ha),Nat.cast_add,Nat.cast_one,spanInsert,
      sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr hb)]
    ring
  have hp : 0 < (Rᶜ.card:ℝ) := by exact_mod_cast hne
  calc
    _ = ∑ i ∈ zeroSites L R, F i := by rw [sum_congr rfl e];simp
    _ ≤ ∑ i ∈ Rᶜ, F i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => a i hi)
    _ = _ := by
      unfold F defectMean totalMean
      rw [fixedOne,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sub,mul_div_cancel₀ _ hp.ne']

theorem repin (L : Parent K n) (R : Finset (Fin n)) (m M q : ℕ)
    (hm : m+R.card=n) (hq : 0 < q) (hs : q+1 ≤ M) (hM : M ≤ m) :
    DiscreteConvex m (defectMean L R) ∧ defectMean L R 0 = 0 ∧
    defectMean L R q/q ≤ totalMean L R M/M ∧
    (∀ i ∉ R, defectMean L (insert i R) q/q ≤
      m*totalMean L R M/(M*((M:ℝ)-1))) ∧
    (zeroSites L R).card*(M:ℝ) ≤ m*totalMean L R M := by
  have mc : Rᶜ.card = m := by rw [card_compl,Fintype.card_fin];omega
  obtain ⟨hc,hz⟩ := defectConvex L R
  rw [mc] at hc
  have hr : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hv : defectMean L R M ≤ totalMean L R M := sub_le_self _ (nullityNonneg _ _)
  refine ⟨hc,hz, (hc.ratio hz hq (by omega) hM).trans
    (div_le_div_of_nonneg_right hv hr.le), ?_, ?_⟩
  · intro i hi
    have hi' := mem_compl.mpr hi
    have he : (insert i R)ᶜ = Rᶜ.erase i := by
      ext j; simp
    have hpin : (M:ℝ)*totalMean L (insert i R) (M-1) ≤ m*totalMean L R M := by
      have e := pinBound Rᶜ (fun T => nullity L (R ∪ T)) (M-1) (by omega)
        (fun _ => nullityNonneg _ _) i hi'
      rw [mc,Nat.sub_add_cancel (by omega : 1 ≤ M),Nat.cast_sub (by omega : 1 ≤ M),
        Nat.cast_one,sub_add_cancel] at e
      unfold totalMean
      rw [he]
      simpa only [union_insert,insert_union] using e
    obtain ⟨g,g₀⟩ := defectConvex L (insert i R)
    apply (g.ratio g₀ hq (show q ≤ M-1 by omega)
      (by rw [he,card_erase_of_mem hi'];omega)).trans
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one, ← div_div]
    have h : (2:ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [le_div_iff₀ hr,mul_comm]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (nullityNonneg L (insert i R))) hr.le).trans hpin
  · have a := zeroSiteCount L R (by omega)
    rw [mc] at a
    have b := hc.ratio hz (show 0 < 1 by decide) (show 1 ≤ M by omega) hM
    rw [Nat.cast_one, div_one] at b
    have c := (le_div_iff₀ hr).mp (b.trans (div_le_div_of_nonneg_right hv hr.le))
    have d := mul_le_mul_of_nonneg_right a hr.le
    rw [mul_assoc] at d
    exact d.trans (mul_le_mul_of_nonneg_left c (by positivity))
