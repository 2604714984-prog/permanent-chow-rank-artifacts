module
public import PermAllN.Wave93B.Enlarge

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

theorem extend_off {a : ℕ} {F O : Finset (Face n)} (ht : t ∉ B)
    (ha : 0 < a) (hf : ∀ X : Face n, X.card=a → t ∉ X → X ∈ F) (hc : Covers F (good t B 2) O) :
    good t B (a+2) ⊆ O := by
  intro S hS
  obtain ⟨he,hg⟩ := (is_good ht).mp hS
  have ex : ∃ T : Face n, T ⊆ S ∧ T ∈ good t B 2 ∧ (t ∈ S → t ∈ T) := by
    by_cases hs : t ∈ S
    · obtain ⟨i,hi,hn,hy⟩ := hg hs
      exact ⟨{t,i},insert_subset_iff.mpr ⟨hs,singleton_subset_iff.mpr hi⟩,(is_edge ht hn.symm).mpr ⟨fun _ => hy,fun _ => ht⟩,by simp⟩
    obtain ⟨T,hT,ht'⟩ := exists_subset_card_eq (by omega : 2 ≤ S.card)
    exact ⟨T,hT,(is_good ht).mpr ⟨ht',fun h => (hs (hT h)).elim⟩,by tauto⟩
  obtain ⟨T,hT,ht',hu⟩ := ex
  have hd : S \ T ∈ good t B a := (is_good ht).mpr
    ⟨by rw [card_sdiff_of_subset hT,he,((is_good ht).mp ht').1];omega,
      fun h => ((mem_sdiff.mp h).2 (hu (mem_sdiff.mp h).1)).elim⟩
  simpa only [sdiff_union_of_subset hT] using hc _ (hf _ ((is_good ht).mp hd).1 (fun h => (mem_sdiff.mp h).2 (hu (mem_sdiff.mp h).1))) _ ht' disjoint_sdiff_self_left

set_option maxHeartbeats 1800000 in
theorem weak_slice {I : Type*} [CharZero K] (L : I → Parent K n) (S : Finset I) (u : I)
    {p q : ℕ} (hn : (n=10 ∧ p=14 ∧ q=3) ∨ (n=11 ∧ p=6 ∧ q=1))
    (ht : t ∉ B) (hb : B.card=n-3) (hH : leaders (Wave93.Y (L u)) = good t B 2)
    (hw : q*outp L S u 4 < p*inp L S u 2) :
    inp L S u 2 ≤ (n-1).choose 2+2 ∧ inp L S u 4 ≤ outp L S u 4 + (n-10) ∧
    n.choose 6 ≤ outp L S u 6 + B.card.choose 5 ∧
    n.choose 4 ≤ outp L S u 4 + B.card.choose 3 + 2*(n-10) := by
  let A := slice (W L 2) S u
  let O := slice (M L 4) S u
  have hc : Covers (leaders A) (leaders (Wave93.Y (L u))) (leaders O) := physical_cover L S u 2
  rw [hH] at hc
  have hw' : q*(leaders O).card < p*(leaders A).card := by rw [leaders_card,leaders_card];exact hw
  obtain ⟨hbase,hmiss,hf,hf'⟩ := weak_pair hn ht hb (fun _ h => leader_size h) hc hw'
  have hm := missing_good (a:=2) ht hc (fun _ h => leader_size h) hbase
  rw [show n-1-B.card=2 by omega] at hm
  have hmd := hm.trans (Nat.mul_le_mul_left 2 hmiss)
  have hl : ∀ X ∈ piv ((A.map embedLayer) ⊔ imageY (L u)), X.card=2 := by
    have hh : piv ((A.map embedLayer) ⊔ imageY (L u)) ⊆
        leaders (⊤ : Submodule K (Layer K (Fin n) 2)) :=
      piv_mono (sup_le (Submodule.map_mono le_top) (Submodule.map_mono le_top))
    exact fun _ h => leader_size (hh h)
  rw [leaders_card] at hf hf'
  refine ⟨hf,?_,?_,?_⟩
  · have h := algebraic_budget (P:=L u) (O:=O.map embedLayer) hn ht hb hH hl
      (slice_prod L S u 2) hmd (by rw [dim_map embedLayer_injective];exact hf)
      (by rw [dim_map embedLayer_injective];exact hf')
      (by rw [dim_map embedLayer_injective,dim_map embedLayer_injective];exact hw)
    have he := (Submodule.finrank_mono (Submodule.map_mono (slice_actual L S u 4).2)).trans h
    rwa [dim_map embedLayer_injective,dim_map embedLayer_injective] at he
  · have he : base t (leaders O) = (univ.erase t).powersetCard 4 :=
      eq_of_subset_of_card_le (base_sub t (fun _ h => leader_size h))
        (by rw [card_powersetCard];simpa using hbase)
    have h6 : good t B 6 ⊆ leaders (slice (M L 6) S u) := by
      apply extend_off (a:=4) (F:=leaders (slice (W L 4) S u)) ht (by decide)
      · intro X hx hn
        have hh : X ∈ base t (leaders O) := by
          rw [he]
          exact mem_powersetCard.mpr ⟨fun y hy => mem_erase.mpr ⟨by grind,mem_univ _⟩,hx⟩
        exact piv_mono (Submodule.map_mono (slice_actual L S u 4).1) (mem_filter.mp hh).1
      rw [← hH];exact physical_cover L S u 4
    have e := card_le_card h6
    rw [leaders_card] at e
    rw [← good_card ht (by decide : 0 < 6)]
    exact Nat.add_le_add_right e _
  have he := gap_count (O.map embedLayer) t B
  rw [dim_map embedLayer_injective] at he
  have h4 := good_card ht (by decide : 0 < 4)
  change n.choose 4 ≤ finrank K O + B.card.choose (4-1) + 2*(n-10)
  unfold leaders at hmd
  norm_num only [Nat.reduceAdd] at hmd
  omega

end Star

end PermAllN.Wave93B

