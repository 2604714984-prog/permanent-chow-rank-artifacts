module

public import PermExit1.F4Transport
public import PermExit1.F4Complete

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_W.W
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable [CharZero K] {p l : ℕ}

def sliceMap (P : Parent K n) (p : ℕ) :=
  (act.flip (term P).val).domRestrict (opSpace K n p)

theorem slice_rank (P : Parent K n) (hp : p ≤ n) :
    finrank K (range (sliceMap P p)) = Htrue P p hp := by
  have hker : ker (sliceMap P p) = Ann (term P) p hp := by
    ext1 a;rw [mem_ker,mem_Ann];rfl
  have h := finrank_range_add_finrank_ker (sliceMap P p)
  have r := finrank_range_add_finrank_ker (read P p hp)
  rw [hker] at h
  rw [read_ker,range_eq_top.mpr (read_surj P p hp),finrank_top] at r
  exact Nat.add_right_cancel (h.trans r.symm)

theorem slice_le (P : Parent K n) (sz : p+l=n) :
    range (sliceMap P p) ≤ SubprodSpan P l := by
  rintro _ ⟨a,rfl⟩
  change act a.val (term P).val ∈ _
  rw [act_slice _ (by omega)]
  apply Submodule.sum_mem
  intro S _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨S.valᶜ,by
    rw [card_compl,Fintype.card_fin,S.property];omega⟩,rfl⟩)

theorem equal_slice (P Q : Parent K n) (sz : p+l=n) (hp : p ≤ n)
    (h : n.choose p ≤ Htrue P p hp) (inc : SubprodSpan P l ≤ range (sliceMap Q p)) :
    SubprodSpan P l = SubprodSpan Q l ∧ n.choose p ≤ Htrue Q p hp := by
  classical
  have hpq := (slice_le P sz).trans inc
  have hq := h.trans ((slice_rank P hp).ge.trans (Submodule.finrank_mono hpq))
  refine ⟨?_,hq.trans (slice_rank Q hp).le⟩
  have hr : range (sliceMap Q p) = range (sliceMap P p) := by
    symm
    apply Submodule.eq_of_le_of_finrank_le hpq
    rw [slice_rank P hp,slice_rank Q hp]
    have he := Htrue_add_inner Q p hp
    have ht := Submodule.finrank_le (Phi Q p hp)
    rw [layer_finrank] at ht
    omega
  have sur := rank_top Q hp (hq.trans (slice_rank Q hp).le)
  apply le_antisymm (inc.trans (slice_le Q sz))
  apply Submodule.span_le.mpr
  rintro _ ⟨A,rfl⟩
  apply slice_le P sz
  rw [← hr]
  obtain ⟨a,ha⟩ := sur (Pi.single (⟨A.valᶜ,by
    rw [card_compl,Fintype.card_fin,A.property];omega⟩ : Sub (Fin n) p) 1)
  exact ⟨a,single_slice _ sz hp A a ha⟩

omit [CharZero K] in
theorem proportional (P Q : Parent K n) (π : Equiv.Perm (Fin n)) (u : Fin n → Kˣ)
    (eq : ∀ j, Q (π j) = u j • P j) : term Q = (∏ j, (u j : K)) • term P := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower,term_apply,term_apply,← Equiv.prod_comp π]
  have he (j) : (linear K n (Q (π j))).val = (u j : K) • (linear K n (P j)).val := by
    rw [eq];change (linear K n ((u j : K) • P j)).val = _;rw [map_smul];rfl
  simp_rw [he,smul_eq_C_mul]
  rw [prod_mul_distrib,map_prod]

variable [Fintype ι] {w : ι → K} {L : ι → Parent K n} {n3 : 3 ≤ n}
  {D H B : Finset ι} {i k : ι} (ord : WOrder w L n3 D H B)

omit [CharZero K] in
theorem independent (ord : WOrder w L n3 D H B) : PairwiseNonproportional L := by
  classical
  intro i k ne r h
  obtain ⟨f,hf⟩ := ((Finsupp.lapply i).comp ord.ind.repr).exists_extend
  have he (j) : f (term (L j)) = if j = i then 1 else 0 := by
    have e := LinearMap.congr_fun hf
      (⟨term (L j),Submodule.subset_span ⟨j,rfl⟩⟩ :
        Submodule.span K (Set.range (term ∘ L)))
    rw [comp_apply,comp_apply,ord.ind.repr_eq_single j _ rfl] at e
    exact e.trans (Finsupp.single_apply ..)
  have hi := he i
  rw [h,map_smul,he,ite_eq_right ne.symm,smul_zero,ite_eq_left rfl] at hi
  exact zero_ne_one hi

theorem low_zero (hi : i ∈ H) (hk : k ∈ B) {A : Sub (Fin n) ord.sizes.l}
    {a} (ha : Isolator ord i A a) : act a.val (term (L k)).val = 0 := by
  obtain ⟨r,hr⟩ := (transport ord hi hk).2
  rw [hr A a ha]
  by_cases rz : r = 0
  · rw [rz,zero_smul]
  exfalso
  let e := ord.sizes
  have h := (max_read _ _ _ (ord.high i hi)).1
  have inc : SubprodSpan (L i) e.l ≤ range (sliceMap (L k) e.p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨C,rfl⟩
    obtain ⟨b,hb⟩ := (isolate ord hi).2 C
    apply (Submodule.smul_mem_iff _ rz).mp
    exact ⟨b,(hr C b hb).trans (congrArg (fun y => r • y) hb.2)⟩
  obtain ⟨eq,hk'⟩ := equal_slice (L i) (L k) e.dual e.pn h inc
  obtain ⟨π,u,hπ⟩ := hit (L i) (L k) ⟨e.dual,e.p2,e.l2,e.room⟩
    ⟨(isolate ord hi).1,local_indep _ _ (rank_top _ _ hk') e.dual (le_trans (by decide) e.p2)⟩ eq
  have ne : k ≠ i := fun h => (split_order ord.partition i).2 hi |>.2 (h ▸ hk)
  exact independent ord k i ne _ (proportional _ _ π u hπ)

theorem noHigh :
    H = ∅ ∧ ∀ j, j ≤ ord.sizes.p → ∀ hj : j ≤ n, Z L univ j hj = Z L D j hj := by
  classical
  have hH : H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨S,_,hs⟩ := exists_subset_card_eq (show ord.sizes.l ≤ (univ : Finset (Fin n)).card by
      rw [card_univ,Fintype.card_fin];have := ord.sizes.dual;omega)
    let A : Sub (Fin n) ord.sizes.l := ⟨S,hs⟩
    obtain ⟨a,ha⟩ := (isolate ord hi).2 A
    have hz : act a.val (target K n).val = 0 := (mem_Ann _ _ _).mp ha.1.2
    have ht : ∑ k, w k • term (L k) = target K n := ord.ht
    rw [← ht,Submodule.coe_sum,map_sum] at hz
    rw [sum_eq_single_of_mem i (mem_univ _) (by
      intro k _ ne
      rw [Submodule.coe_smul_of_tower,map_smul]
      have hk : act a.val (term (L k)).val = 0 := by
        rcases (split_order ord.partition k).1 with hd|hh|hb
        · exact (mem_IF _ _ _ _ _).mp ha.1.1 k (mem_union.mpr (.inl hd))
        · exact (mem_IF _ _ _ _ _).mp ha.1.1 k (mem_union.mpr (.inr (mem_erase.mpr ⟨ne,hh⟩)))
        · exact low_zero ord hi hb ha
      rw [hk,smul_zero])] at hz
    rw [Submodule.coe_smul_of_tower,map_smul,ha.2] at hz
    exact subprod_ne ((nonzeroProduct _).mp (ord.nz i).2) A.val
      ((smul_eq_zero.mp hz).resolve_left (ord.nz i).1)
  refine ⟨hH,fun j hj hjn => (polar_eq _ _ _ _ _).mpr ?_⟩
  apply le_antisymm (if_anti L D _ _ (subset_univ D))
  apply le_iInf₂
  intro k _
  apply descend_ann L D _ _ _ ord.sizes.pn hj
  intro a ha
  have eq : front D H = D := by simp [front,hH]
  rw [mem_Ann]
  rcases (split_order ord.partition k).1 with hd|hh|hb
  · exact (mem_IF _ _ _ _ _).mp ha k hd
  · simp [hH] at hh
  · exact (mem_IF _ _ _ _ _).mp (low_p ord (by rwa [eq])) k hb

end PermExit1.F4_W.W
