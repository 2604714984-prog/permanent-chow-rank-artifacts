import PDirect
import PScalarOrder

/-! Identify the list in the scalar transport with the index order
used to isolate high positions. All predecessor sets are preserved. -/
noncomputable section
namespace Paper1.Direct
open PermExit1 PermExit1.F4_0 PermExit1.F4_W Perm86.Merge.W
open PermExit1P3 PermExit1P3.Book Finset
open scoped Classical

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
universe u v
variable {ι : Type v} [Fintype ι] {n : ℕ}

private def enumerate (xs : List ι) (nd : xs.Nodup) (cover : xs.toFinset = univ) :
    IndexOrder ι :=
  ⟨xs.length,Equiv.ofBijective xs.get ⟨List.nodup_iff_injective_get.mp nd,
    fun i => List.mem_iff_get.mp (List.mem_toFinset.mp (by rw [cover]; exact mem_univ i))⟩⟩

omit [Fintype ι] in
private theorem membership {xs : List ι} (nd : xs.Nodup) (a b : List ι) (e : xs = a ++ b)
    (t : Fin xs.length) :
    (xs.get t ∈ a ↔ t.val < a.length) ∧ (xs.get t ∈ b ↔ a.length ≤ t.val) := by
  subst xs
  have dis := (List.nodup_append.mp nd).2.2
  rw [List.get_eq_getElem]
  by_cases h : t.val < a.length
  · rw [List.getElem_append_left h]
    have hm : a[t.val] ∈ a := List.getElem_mem h
    have out : a[t.val] ∉ b := fun e => dis _ hm _ e rfl
    simp [h,hm,out,not_le.mpr h]
  · have he := le_of_not_gt h
    rw [List.getElem_append_right he]
    have hb : t.val-a.length < b.length := by
      have ht : t.val < a.length + b.length := t.isLt.trans_eq List.length_append
      omega
    have hm : b[t.val-a.length] ∈ b := List.getElem_mem hb
    have out : b[t.val-a.length] ∉ a := fun e => dis _ e _ hm rfl
    simp [h,he,hm,out]

private theorem ordered {xs : List ι} (nd : xs.Nodup) (cover : xs.toFinset = univ)
    (a b c : List ι) (e : xs = a ++ (b ++ c)) :
    Ordered (enumerate xs nd cover) a.toFinset b.toFinset c.toFinset := by
  refine ⟨a.length,(a ++ b).length,by simp,?_,?_⟩
  · change _ ≤ xs.length
    rw [e]
    simp
  intro i
  change (xs.get i ∈ a.toFinset ↔ _) ∧ (xs.get i ∈ b.toFinset ↔ _) ∧ (xs.get i ∈ c.toFinset ↔ _)
  rw [List.mem_toFinset,List.mem_toFinset,List.mem_toFinset]
  have x := membership nd a (b ++ c) e i
  have y := membership nd (a ++ b) c (by rw [List.append_assoc,e]) i
  simp only [List.mem_append] at x y
  refine ⟨x.1,?_,y.2⟩
  exact ⟨fun h => ⟨x.2.mp (.inl h),y.1.mp (.inr h)⟩,
    fun h => (y.1.mpr h.2).resolve_left (fun ha => (not_lt.mpr h.1) (x.1.mp ha))⟩

private theorem predecessors {xs : List ι} (nd : xs.Nodup) (cover : xs.toFinset = univ)
    (a b : List ι) (i : ι) (e : xs = a ++ i :: b) :
    predSet (enumerate xs nd cover) i = a.toFinset := by
  subst xs
  let π := enumerate (a ++ i :: b) nd cover
  let k : Fin (a ++ i :: b).length := ⟨a.length,by simp⟩
  have hk : π.enum.symm i = k := by
    apply (π.enum.symm_apply_eq).mpr
    change i = (a ++ i :: b).get k
    rw [List.get_eq_getElem,List.getElem_append_right (show a.length ≤ k.val from le_rfl)]
    simp [k]
  ext y
  change y ∈ π.before (π.enum.symm i) ↔ y ∈ a.toFinset
  rw [hk]
  unfold IndexOrder.before
  rw [mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact (membership nd a (i :: b) rfl j).1.mpr (mem_filter.mp hj).2
  · intro hy
    refine ⟨π.enum.symm y,mem_filter.mpr ⟨mem_univ _,?_⟩,π.enum.apply_symm_apply _⟩
    apply (membership nd a (i :: b) rfl (π.enum.symm y)).1.mp
    change π.enum (π.enum.symm y) ∈ a
    rwa [π.enum.apply_symm_apply]

variable {K : Type u} [Field K] [CharZero K] {L : ι → Parent K n} {h : 2 ≤ n}
    {o : Split44 (reads L h) univ}

/-- The ordered blocks, full test, hit and individual increments in (33).
No high or low position is removed in the conversion. -/
theorem afterVanishing (p5 : 5 ≤ primary n) (t : Transport o (ledger L h univ))
    (result : Conclusion t) (len : Fintype.card ι = PermExit1.G n) :
    ∃ π, ScalarOrder.AfterVanishing L p5 π ((reads L h).whole univ)
      o.H.toFinset o.B.toFinset := by
  have vanish := result.vanish (by rw [card_univ]; exact len)
  let r := reads L h
  let D := r.whole univ
  obtain ⟨nd,cover,full⟩ := o.ordered (ScalarOrder.large p5)
  let π := enumerate o.enum nd cover
  have enum : o.enum = D.toList ++ (o.H ++ o.B) := by
    simp [Split44.enum,vanish.middle,vanish.small,vanish.tail,D,r]
  have prev (i) (hi : i ∈ o.H ++ o.B) :
      t.v i = (vInc L h (predSet π i) i (primary n) (ScalarOrder.sizes p5).pn : ℝ) ∧
      t.bh i = (bInc L h (predSet π i) i (n-n/2) (Nat.sub_le _ _) : ℝ) := by
    obtain ⟨a,b,e⟩ := List.append_of_mem hi
    have hp : predSet π i = r.before univ ∪ a.toFinset := by
      have eq : o.enum = (D.toList ++ a) ++ i :: b := by rw [enum,e,List.append_assoc]
      rw [show predSet π i = _ from predecessors nd cover _ _ _ eq,List.toFinset_append,
        toList_toFinset]
      change D ∪ a.toFinset = ((reads L h).middle univ ∪ D) ∪ a.toFinset
      rw [vanish.middle,empty_union]
    obtain ⟨v,_,k⟩ := t.readsAt a i b e
    rw [hp]
    refine ⟨v,?_⟩
    let E := r.before univ ∪ a.toFinset
    have step : kRank L h (insert i E) (n-n/2) (Nat.sub_le _ _) =
        kRank L h E (n-n/2) (Nat.sub_le _ _) + bInc L h E i (n-n/2) (Nat.sub_le _ _) :=
      (PermExit1.increment (ordinary L h) E i _ (Nat.sub_le _ _)).2.1
    have deg : endW n true ≤ n := by simp [endW]
    rw [k,priced L h _ deg,priced L h _ deg]
    change (kRank L h (insert i E) (n-n/2) (Nat.sub_le _ _) : ℝ) -
      kRank L h E (n-n/2) (Nat.sub_le _ _) = _
    rw [step,Nat.cast_add,add_sub_cancel_left]
  refine ⟨π,?_,?_,?_,?_,?_⟩
  · simpa only [toList_toFinset] using ordered nd cover D.toList o.H o.B enum
  · intro i
    exact ⟨fun hi => ((full i).mp hi).2,fun hi => (full i).mpr ⟨mem_univ _,hi⟩⟩
  · have z := vanish.hit
    have hp : primary n ≤ n := (ScalarOrder.sizes p5).pn
    change (ledger L h univ).gap D (primary n) = 0 at z
    rw [gap,cost L h _ hp,sub_eq_zero,layer,← Nat.cast_pow,Nat.cast_inj] at z
    have rank := (balanceRanks L h D _ hp).2
    rw [← z] at rank
    exact Nat.add_right_cancel (rank.trans (Nat.zero_add _).symm)
  · intro i hi
    have he := List.mem_toFinset.mp hi
    have v := (prev i (List.mem_append.mpr (.inl he))).1.symm.trans (vanish.high i he)
    unfold layer at v
    exact_mod_cast v
  · intro i hi
    have he := List.mem_toFinset.mp hi
    obtain ⟨v,b⟩ := prev i (List.mem_append.mpr (.inr he))
    obtain ⟨hv,hb⟩ := vanish.low i he
    exact ⟨Nat.cast_eq_zero.mp (v.symm.trans hv),Nat.cast_eq_zero.mp (b.symm.trans hb)⟩

end Paper1.Direct
