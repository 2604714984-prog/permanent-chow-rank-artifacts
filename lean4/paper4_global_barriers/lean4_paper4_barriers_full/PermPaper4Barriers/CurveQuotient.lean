module
public import PermPaper4Barriers.CurveJets
public import PermPaper4Barriers.CurveDerivative

open Finset Module MvPolynomial
open scoped Classical
noncomputable section
namespace PermPaper4Barriers.CurveA
open Curve
@[expose] public section

variable {n : ℕ} (K : Type) [Field K]

def flatBatch (S : Finset (Signs n)) :=
  special (⨆ s ∈ S, derivatives 3 (generic (curveAParent K n s)))

def projected (S : Finset (Signs n)) := (flatBatch K S).map (target K n).mkQ

def kflat (S : Finset (Signs n)) := finrank K (projected K S)

variable (hn : 4 ≤ n)

include hn in
theorem to_limit (S : Finset (Signs n)) : flatBatch K S = limit K 3 S := by
  rw [flatBatch,batch_eq K (by omega) (by omega)]; rfl

include hn in
theorem finite_batch (S : Finset (Signs n)) : FiniteDimensional K (flatBatch K S) := by
  rw [to_limit K hn]
  exact limit_finite .. 

include hn in
theorem finite_image (S : Finset (Signs n)) : FiniteDimensional K (projected K S) := by
  have := finite_batch K hn S
  unfold projected
  infer_instance

theorem mixed_target (J : Columns n 3) :
    mixed K hn (pick J).a (pick J).b (pick J).c ∈ target K n := by
  let i : Fin n := ⟨1,by omega⟩
  let j : Fin n := ⟨2,by omega⟩
  let k : Fin n := ⟨0,by omega⟩
  exact cross_target K (i := i) (j := j) (k := k) (by simp [i,j]) (by simp [i,k])
      (by simp [j,k]) (pick J).ab (pick J).ac (pick J).bc

def visible (hn : 4 ≤ n) (J : Columns n 3) (r : Fin 4) : Form n K :=
  if r = 3 then third K hn (pick J).a (pick J).b (pick J).c else jet K hn J r

def scan (hn : 4 ≤ n) (J : Columns n 3) (r : Fin 4) : Fin n × Fin n → K :=
  if r = 3 then lastProbe K hn J else jetProbe K hn J r

theorem dual_pair (J T : Columns n 3) (r s : Fin 4) :
    eval (scan K hn J r) (visible K hn T s) = if (J,r) = (T,s) then 1 else 0 := by
  by_cases h : T = J
  · subst T
    by_cases e : s = 3
    · subst s
      by_cases d : r = 3
      · subst r; simpa [scan,visible] using last_one K hn J
      fin_cases r <;> simp_all [scan,visible,third,singleRow,jetProbe,detector,
        (pick J).ab,(pick J).ac,(pick J).bc,Ne.symm (pick J).ab,Ne.symm (pick J).ac,Ne.symm (pick J).bc]
    by_cases d : r = 3
    · subst r; simp [scan,visible,e,Ne.symm e,last_zero]
    simp [scan,visible,e,d,diagonal]
  rw [ite_eq_right (fun he => h (congrArg Prod.fst he).symm)]
  unfold scan visible
  split_ifs
  all_goals
    try exact off K hn _ _ _ J T h s
  all_goals
    have hs : ¬ T.val ⊆ J.val := fun hs =>
      h (Subtype.ext (eq_of_subset_of_card_le hs (by rw [J.property,T.property])))
    obtain ⟨d,hd,he⟩ := not_subset.mp hs
    have hz (i j k l : Fin n) : detector K i j k (pick J).a (pick J).b (pick J).c (l,d) = 0 := by
      rw [(pick J).cols] at he
      simp only [mem_insert,mem_singleton,not_or] at he
      simp [detector,he.1,he.2.1,he.2.2]
    rw [(pick T).cols] at hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> simp [third,singleRow,lastProbe,jetProbe,hz]

theorem scan_target (J : Columns n 3) (r : Fin 4) {f : Form n K} (hf : f ∈ target K n) :
    eval (scan K hn J r) f = 0 := by
  let z : Fin n := ⟨0,by omega⟩
  let row : Fin n := ⟨max r.val 1,by omega⟩
  apply two_row_vanish K (i := z) (j := row) (by simp [z,row]; omega) _ _ hf
  intro i j hi hj
  fin_cases r <;> simp [scan,jetProbe,lastProbe,detector,row,z] at hi hj ⊢ <;>
    simp [hi,hj]

def output (hn : 4 ≤ n) (p : Columns n 3 × Fin 4) :=
  (target K n).mkQ (visible K hn p.1 p.2)

theorem output_independent : LinearIndependent K (output K hn) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf p
  let g := fun q : Columns n 3 × Fin 4 => f q • visible K hn q.1 q.2
  have ht : ∑ q, g q ∈ target K n := by
    rw [← Submodule.ker_mkQ (target K n),LinearMap.mem_ker,map_sum]
    simpa only [output,g,map_smul] using hf
  obtain ⟨J,r⟩ := p
  have he := scan_target K hn J r ht
  rw [map_sum,sum_eq_single_of_mem (J,r) (mem_univ _)] at he
  · simpa [g,smul_eq_C_mul,dual_pair] using he
  rintro ⟨T,s⟩ _ h
  simp only [g,smul_eq_C_mul,map_mul,eval_C,dual_pair,ite_eq_right (Ne.symm h),mul_zero]

include hn in
theorem quotient_formula (S : Finset (Signs n)) :
    kflat K S + finrank K (flatBatch K S ⊓ target K n : Submodule K (Form n K)) =
      finrank K (flatBatch K S) := by
  let W := flatBatch K S
  have : FiniteDimensional K W := finite_batch K hn S
  have h := ((target K n).mkQ.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← W.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,Submodule.ker_mkQ] at h
  exact h

variable [CharZero K]

include hn in
theorem middle_eq {m : ℕ} (hm : m = 3 ∨ m = 7) :
    projected K (mid n m) = projected K (small n) := by
  rw [projected,projected,to_limit K hn,to_limit K hn]
  refine le_antisymm ?_ (Submodule.map_mono (include_limit K (subset_insert _ _)))
  rw [four_span K hn hm,Submodule.map_le_iff_le_comap,Submodule.comap_map_mkQ]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨J,r⟩,rfl⟩
  obtain ⟨h0,h1,h2,_⟩ := members K hn J (Subset.refl (small n))
  fin_cases r
  · exact Submodule.mem_sup_right h0
  · exact Submodule.mem_sup_right h1
  · exact Submodule.mem_sup_right h2
  · exact Submodule.mem_sup_left (mixed_target K hn J)

include hn in
theorem small_rank : kflat K (small n) = 3 * n.choose 3 := by
  have hf := finite_image K hn (small n)
  have hb := finite_batch K hn (small n)
  have hs : (small n).card ≤ 3 := (card_insert_le ..).trans (Nat.succ_le_succ
    ((card_insert_le ..).trans (by simp)))
  apply le_antisymm
  · unfold kflat projected
    refine (Submodule.finrank_map_le ..).trans ?_
    rw [to_limit K hn, mul_comm 3]
    exact (cap K 3 (small n)).trans (by rw [card_columns]; gcongr)
  let p : Columns n 3 × Fin 3 → Columns n 3 × Fin 4 := fun q => (q.1,q.2.castSucc)
  have hi : Function.Injective p := by
    rintro ⟨J,r⟩ ⟨T,s⟩ e
    simp [p] at e
    exact Prod.ext e.1 e.2
  have hle : Submodule.span K (Set.range (output K hn ∘ p)) ≤ projected K (small n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨J,r⟩,rfl⟩
    refine ⟨visible K hn J r.castSucc,?_,rfl⟩
    rw [to_limit K hn]
    obtain ⟨h0,h1,h2,_⟩ := members K hn J (Subset.refl (small n))
    fin_cases r
    · exact h0
    · exact h1
    · exact h2
  have h := Submodule.finrank_mono hle
  rw [finrank_span_eq_card ((output_independent K hn).comp p hi),
    Fintype.card_prod,card_columns,Fintype.card_fin,mul_comm] at h
  exact h

def full (n : ℕ) := insert (mask n 7) (mid n 3)

include hn in
theorem full_lower : 4 * n.choose 3 ≤ kflat K (full n) := by
  have hf := finite_image K hn (full n)
  have hle : Submodule.span K (Set.range (output K hn)) ≤ projected K (full n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨J,r⟩,rfl⟩
    refine ⟨visible K hn J r,?_,rfl⟩
    rw [to_limit K hn]
    obtain ⟨h0,h1,h2,_,h3⟩ := members K hn J
      (show small n ⊆ full n from (subset_insert _ _).trans (subset_insert _ _))
    fin_cases r
    · exact h0
    · exact h1
    · exact h2
    · exact h3 (by simp [full,mid]) (by simp [full])
  have h := Submodule.finrank_mono hle
  rw [finrank_span_eq_card (output_independent K hn), Fintype.card_prod,card_columns,
    Fintype.card_fin,mul_comm] at h
  exact h

include hn in
theorem full_rank : kflat K (full n) = 4 * n.choose 3 := by
  refine le_antisymm ?_ (full_lower K hn)
  have hf := finite_batch K hn (full n)
  let V := flatBatch K (full n) ⊓ target K n
  have hv : FiniteDimensional K V := Submodule.finiteDimensional_of_le
    (show V ≤ flatBatch K (full n) from inf_le_left)
  let p := fun J : Columns n 3 => (J,(3 : Fin 4))
  have hi : Function.Injective p := fun _ _ h => congrArg Prod.fst h
  have hle : Submodule.span K (Set.range (fun J : Columns n 3 => jet K hn J 3)) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨J,rfl⟩
    refine ⟨?_,mixed_target K hn J⟩
    rw [to_limit K hn]
    exact (members K hn J (show small n ⊆ full n from
      (subset_insert _ _).trans (subset_insert _ _))).2.2.2.1 (Or.inr (mem_insert_self ..))
  have h := Submodule.finrank_mono hle
  have ht : LinearIndependent K (fun J : Columns n 3 => jet K hn J 3) :=
    (independent_jets K hn).comp p hi
  rw [finrank_span_eq_card ht,card_columns] at h
  have hb := quotient_formula K hn (full n)
  have hu : finrank K (flatBatch K (full n)) ≤ n.choose 3 * 5 := by
    rw [to_limit K hn,← card_columns]
    refine (cap K 3 (full n)).trans (Nat.mul_le_mul_left _ ?_)
    unfold full mid small
    exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans
        (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))))
  have hm : kflat K (full n) + n.choose 3 ≤ n.choose 3 * 5 :=
    (Nat.add_le_add_left h _).trans (hb.le.trans hu)
  omega

include hn in
/-- Adding mask 7 to the three-mask batch gives no new quotient vector. The same
additional mask over the other four-mask batch adds all column triples. -/
theorem marginal :
    kflat K (insert (mask n 7) (small n)) = kflat K (small n) ∧
    kflat K (insert (mask n 7) (mid n 3)) = kflat K (mid n 3) + n.choose 3 := by
  have ha (m) (h : m = 3 ∨ m = 7) : kflat K (mid n m) = kflat K (small n) := by
    rw [kflat,middle_eq K hn h]; rfl
  refine ⟨ha 7 (Or.inr rfl),?_⟩
  change kflat K (full n) = _
  rw [full_rank K hn,ha 3 (Or.inl rfl),small_rank K hn]
  omega

include hn in
theorem non_submodular :
    let S := mid n 3
    let T := mid n 7
    kflat K S + kflat K T < kflat K (S ∪ T) + kflat K (S ∩ T) := by
  dsimp only
  have hu : mid n 3 ∪ mid n 7 = full n := by
    ext z
    simp only [mid,full,mem_union,mem_insert]
    tauto
  have hl : kflat K (small n) ≤ kflat K (mid n 3 ∩ mid n 7) := by
    have := finite_image K hn (mid n 3 ∩ mid n 7)
    apply Submodule.finrank_mono
    apply Submodule.map_mono
    rw [to_limit K hn,to_limit K hn]
    exact include_limit K (subset_inter (subset_insert _ _) (subset_insert _ _))
  have hm := marginal K hn
  change kflat K (mid n 7) = _ ∧ kflat K (full n) = _ at hm
  rw [hu]
  have := Nat.choose_pos (show 3 ≤ n by omega)
  omega

end
end PermPaper4Barriers.CurveA
