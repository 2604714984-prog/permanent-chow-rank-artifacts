module

public import PermExit1.MergeHigh

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 160000
@[expose] public section
noncomputable section
namespace Perm86.Merge
open PermExit1 Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n j : ℕ} {ι : Type v} [Fintype ι] [DecidableEq ι]
    {L : ι → Parent K n} {n2 : 2 ≤ n}

open F3
section Triangular
variable {X : Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  (f : ∀ i, X →ₗ[K] V i) (o : PermExit1P3C.IndexOrder ι) (Z : Submodule K X)
def silence (S : Finset ι) : Submodule K X :=
  Z ⊓ ⨅ i ∈ S, ker (f i)

omit [Fintype ι] [DecidableEq ι] [Module.Finite K X] in
theorem silence_iff (S : Finset ι) (x : X) :
    x ∈ silence f Z S ↔ x ∈ Z ∧ ∀ i ∈ S, f i x = 0 := by
  simp only [silence,Submodule.mem_inf,Submodule.mem_iInf,mem_ker]

def piv (S : Finset ι) (i : ι) :=
  rk ((f i).domRestrict (silence f Z (S ∩ o.beforeEl i)))

theorem triangle (S : Finset ι) :
    (∑ i ∈ S, piv f o Z S i) + finrank K (silence f Z S) = finrank K Z := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_max_image S o.enum.symm hs
      have e : S ∩ o.beforeEl i = S.erase i := by
        ext k
        rw [mem_inter,mem_erase,o.mem_beforeEl_iff]
        exact ⟨fun h => ⟨fun eq => h.2.ne (congrArg _ eq),h.1⟩,
          fun h => ⟨h.2,lt_of_le_of_ne (hm _ h.2) (fun e => h.1 (o.enum.symm.injective e))⟩⟩
      have eq : silence f Z (S.erase i) ⊓ ker (f i) = silence f Z S := by
        ext x
        rw [Submodule.mem_inf,silence_iff,mem_ker,silence_iff]
        constructor
        · rintro ⟨⟨hz,h⟩,a⟩
          refine ⟨hz,fun k hk => ?_⟩
          by_cases he : k = i
          · subst k; exact a
          exact h k (mem_erase.mpr ⟨he,hk⟩)
        · exact fun h => ⟨⟨h.1,fun k hk => h.2 k (mem_erase.mp hk).2⟩,h.2 i hi⟩
      have step := restrict_rank_add (f i) (silence f Z (S.erase i))
      rw [eq] at step
      rw [← sum_erase_add _ _ hi,add_assoc,show piv f o Z S i = _ from
        show piv f o Z S i = rk ((f i).domRestrict (silence f Z (S.erase i))) by rw [piv,e],step]
      refine Eq.trans ?_ (ih (S.erase i) (erase_ssubset hi))
      congr 1
      apply sum_congr rfl
      intro k hk
      have eq' : S ∩ o.beforeEl k = S.erase i ∩ o.beforeEl k := by
        ext y
        simp only [mem_inter,mem_erase,o.mem_beforeEl_iff]
        refine ⟨fun h => ⟨⟨?_,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
        rintro rfl
        exact (hm _ (mem_erase.mp hk).2).not_gt h.2
      rw [piv,piv,eq']
    · rw [not_nonempty_iff_eq_empty.mp hs]
      have e : silence f Z ∅ = Z := by ext x; simp [silence_iff]
      rw [e]; simp
end Triangular

variable [CharZero K] {p : ℕ} {he : 1 ≤ p+2 ∧ p+2 < n}
  {a : EvalFamily L n2} (B : HighData L n2 p (p+2) rfl he a) (wf : WitnessFamily B)

def response := (targetRead a p (by omega)).domRestrict (Lp a B.early p (by omega))
def discard := (Sdagger B wf).mkQ.comp ((response B).comp B.Hlift)

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem sameResponse (x : Lp a B.early p (by omega)) (u : B.U) (h : B.ν u = B.E x) :
    discard B wf u = (Sdagger B wf).mkQ (response B x) := by
  have hu : u ∈ range B.π := by rw [B.proj]; exact ⟨x,h.symm⟩
  have id : B.π u = u := by
    obtain ⟨t,rfl⟩ := hu
    exact LinearMap.congr_fun B.idem t
  have z : B.Hlift u - x ∈ ker B.E := by
    rw [mem_ker,map_sub,sub_eq_zero]
    exact (LinearMap.congr_fun B.sec u).trans ((congrArg B.ν id).trans h)
  change (Sdagger B wf).mkQ (response B (B.Hlift u)) = _
  rw [← sub_eq_zero,← map_sub,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨_,Or.inl ⟨⟨_,z⟩,rfl⟩,rfl⟩

omit [DecidableEq ι] [CharZero K] in
theorem rankDiscard :
    rk (response B) ≤ finrank K (Sdagger B wf) + rk (discard B wf) := by
  have le : (range (response B)).map (Sdagger B wf).mkQ ≤ range (discard B wf) := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    let u : B.U := fun i => (phi (L i) p (by omega)).rangeRestrict (a.e i p x.val)
    exact ⟨u,sameResponse B wf x u rfl⟩
  have h := restrict_rank_add (Sdagger B wf).mkQ (range (response B))
  unfold rk at *
  rw [range_domRestrict,Submodule.ker_mkQ] at h
  exact h.symm.le.trans ((Nat.add_le_add (Submodule.finrank_mono le)
    (Submodule.finrank_mono inf_le_right)).trans_eq (Nat.add_comm ..))

def coordinate (i : ι) : B.U →ₗ[K] Phi (L i) p (by omega) :=
  if h : i ∈ B.high then LinearMap.proj (⟨i,h⟩ : B.high) else 0

omit [Fintype ι] [CharZero K] in
theorem coordAt (i : B.high) (x : B.U) : coordinate B i x = x i := by
  unfold coordinate
  split
  · rfl
  · rename_i h; exact (h i.property).elim

variable (o : PermExit1P3C.IndexOrder ι)
def saving := piv (coordinate B) o (ker (discard B wf)) B.high
def kept (i : ι) := n.choose p - saving B wf o i

omit [CharZero K] in
theorem witnessSave (i : B.high) :
    finrank K (wf.U i) ≤ saving B wf o i := by
  apply Submodule.finrank_mono
  intro u hu
  refine ⟨⟨insertAt L B.high p (by omega) i u,?_⟩,?_⟩
  · rw [silence_iff,mem_ker]
    constructor
    · change (Sdagger B wf).mkQ _ = 0
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨_,Or.inr ⟨i,⟨u,hu⟩,rfl⟩,rfl⟩
    · intro k hk
      obtain ⟨hk,hb⟩ := mem_inter.mp hk
      have ne : (⟨k,hk⟩ : B.high) ≠ i := by
        intro e
        have hh : k = i.val := congrArg Subtype.val e
        exact o.not_mem_beforeEl i (hh ▸ hb)
      rw [coordAt B ⟨k,hk⟩]; simp [insertAt,ne]
  · change coordinate B i (insertAt L B.high p _ i u) = u
    rw [coordAt]; simp [insertAt]

omit [CharZero K] in
theorem priorSave (i : B.high) (early : B.early ⊆ o.beforeEl i) :
    finrank K (Nij a (o.beforeEl i) i p (by omega)) ≤ saving B wf o i := by
  let Z := silence (coordinate B) (ker (discard B wf)) (B.high ∩ o.beforeEl i)
  let R := range ((coordinate B i).domRestrict Z)
  have le : Nij a (o.beforeEl i) i p (by omega) ≤ (R.map (inRad (L i) p (by omega)).mkQ) := by
    rintro _ ⟨x,rfl⟩
    have hx := (mem_readings_ker a _ _ _ _).mp x.property.1
    let z : Lp a B.early p (by omega) :=
      ⟨x.val,(mem_readings_ker a _ _ _ _).mpr (fun k hk => hx k (early hk))⟩
    let u : B.U := fun t => if t.val ∈ o.beforeEl i then 0 else
      (phi (L t) p (by omega)).rangeRestrict (a.e t p x.val)
    have eu : B.ν u = B.E z := by
      funext t
      change (inRad (L t) p _).mkQ (u t) = singleRead a t p _ x.val
      by_cases ht : t.val ∈ o.beforeEl i
      · rw [hx _ ht,show u t = 0 from ite_eq_left ht,map_zero]
      · unfold u; rw [ite_eq_right ht]; rfl
    have uz : u ∈ Z := by
      unfold Z
      rw [silence_iff,mem_ker,sameResponse B wf z u eu]
      have hz : response B z = 0 := mem_ker.mp x.property.2
      refine ⟨by rw [hz,map_zero],?_⟩
      intro k hk
      obtain ⟨hk,hk'⟩ := mem_inter.mp hk
      rw [coordAt B ⟨k,hk⟩]; exact ite_eq_left hk'
    refine ⟨coordinate B i u,⟨⟨u,uz⟩,rfl⟩,?_⟩
    rw [coordAt]
    change (inRad (L i) p _).mkQ (u i) = _
    unfold u; rw [ite_eq_right (o.not_mem_beforeEl _)]; rfl
  exact (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)

omit [CharZero K] in
theorem savedBound (i : ι) : saving B wf o i ≤ n.choose p := by
  refine (Submodule.finrank_le _).trans ?_
  exact (Submodule.finrank_le (imageAt (L i) p)).trans_eq (layer_finrank K n p)

omit [CharZero K] in
theorem rankKept :
    rk (response B) ≤ finrank K (Sdagger B wf) + ∑ i ∈ B.high, kept B wf o i := by
  apply (rankDiscard B wf).trans
  apply Nat.add_le_add_left
  have d := (discard B wf).finrank_range_add_finrank_ker
  have t := triangle (coordinate B) o (ker (discard B wf)) B.high
  have cap : finrank K B.U ≤ ∑ _i ∈ B.high, n.choose p := by
    rw [finrank_pi_fintype]
    refine le_trans (sum_le_sum (g := fun _ => n.choose p) fun i _ =>
      (Submodule.finrank_le _).trans_eq (layer_finrank K n p)) ?_
    simp
  have h : (∑ i ∈ B.high, kept B wf o i) + (∑ i ∈ B.high, saving B wf o i) =
      ∑ _i ∈ B.high, n.choose p := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (savedBound B wf o i)
  refine Nat.le_of_add_le_add_right (show _ + (∑ i ∈ B.high, saving B wf o i) ≤ _ + _ from ?_)
  rw [h]
  exact (Nat.add_le_add_left (Nat.le.intro t) _).trans (d.le.trans cap)
end Perm86.Merge
