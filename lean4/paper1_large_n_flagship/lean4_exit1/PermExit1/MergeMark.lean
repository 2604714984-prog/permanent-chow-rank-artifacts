module

public import PermExit1.MergeTri
public import PermExit1.MergeJoint
public import PermExit1.MergeStep

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge
open PermExit1 Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n j : ℕ} {ι : Type v} [Fintype ι]
    {L : ι → Parent K n} {n2 : 2 ≤ n}

open F3
variable [CharZero K] [DecidableEq ι] {p : ℕ} {he : 1 ≤ p+2 ∧ p+2 < n}
  {a : PermExit1P3C.EvalFamily K n ι L n2}
  (B : PermExit1P3C.HighData K n ι L n2 (slots L n2) p (p+2) rfl he a)
  (s : PermExit1P3C.BoardScale n p (p+2))

theorem board (s : PermExit1P3C.BoardScale n p (p+2)) : PermExit1P3.BoardScale n p (p+2) :=
  ⟨s.degrees,s.short,s.products,s.inject,s.board,s.hit,s.mass,s.cost⟩

include s in
theorem witnesses (miss : ∀ i ∈ B.split.high, ¬F3.FullAt (L i) n2) :
    ∃ wf : WitnessFamily (data B), ∀ i : (data B).high,
      n.choose p ≤ 100 * n^5 * finrank K (wf.U i) ∨
      100*PermExit1P3C.vInc a (B.order.beforeEl i) i p (by omega) ≤ 99*n.choose p := by
  classical
  have get (i : (data B).high) : ∃ U : Submodule K (Phi (L i) p (by omega)),
      (n.choose p ≤ 100 * n^5 * finrank K U ∨
        100*PermExit1P3C.vInc a (B.order.beforeEl i) i p (by omega) ≤ 99*n.choose p) ∧
      ∀ u ∈ U, ∀ f, phi (L i) 1 (by omega) f = 0 →
        ∀ Q : J_phys K n n2, markedWord (L i) n2 (p+2) (by omega) f
          (quadPhi (L i) n2 p (by omega) Q u) = 0 := by
    by_cases small : 100*PermExit1P3C.vInc a (B.order.beforeEl i) i p (by omega) ≤ 99*n.choose p
    · refine ⟨⊥,Or.inr small,?_⟩
      intro u hu f _ Q
      rw [(Submodule.mem_bot K).mp hu,map_zero,markedWord]
      simp
    have hv : PermExit1P3C.vInc a (B.order.beforeEl i) i p (by omega) ≤
        finrank K (Phi (L i) p (by omega)) :=
      ((slots L n2).vInc_le_Htrue a _ _ _ _).trans (widthBoundH (L i) n2 p _).1
    obtain ⟨U,hU,hk⟩ := witness (data B) i i.2 (miss i i.2) (by omega) s.degrees.2 s.short s.products
    exact ⟨U,Or.inl hU,hk⟩
  choose U hU hk using get
  exact ⟨⟨U,hk⟩,hU⟩

include s in
theorem mark (q low : ℕ)
    (miss : ∀ i ∈ B.split.high, ¬F3.FullAt (L i) n2)
    (hq : q = PermExit1P3C.kRank a univ (p+2) (by omega) -
      PermExit1P3C.kRank a (B.split.D1 ∪ B.split.H) (p+2) (by omega))
    (herr : finrank K (PermExit1P3C.highErr (slots L n2) a B.split.D1 B.split.high p (p+2) rfl he B.π) ≤
      PermExit1P3C.Jstar K n n2 * theta B.split + low + q) :
    (PermExit1P3C.RRank a B.split.D1 p (by omega) : ℝ) / (PermExit1P3C.Cbin n (p+2) : ℝ) ≤
        (PermExit1P3C.L_n_cost n : ℝ) * ((((theta B.split + psi B.split : ℕ) : ℝ) / (PermExit1P3C.Cbin n p : ℝ) +
          (low : ℝ) / (PermExit1P3C.Cbin n (p+2) : ℝ)) + (q : ℝ) / (PermExit1P3C.Cbin n (p+2) : ℝ)) ∧
    PermExit1P3C.RRank a (B.split.D1 ∪ B.split.H) p (by omega) ≤ PermExit1P3C.Jstar K n n2 * q := by
  obtain ⟨wf,hw⟩ := witnesses B s miss
  let A := data B
  let r := finrank K (Sdagger A wf)
  let k := kept A wf B.order
  have ov (i : ι) (hi : i ∈ B.split.high) :
      k i + PermExit1P3C.bInc a (B.order.beforeEl i) i p (by omega) ≤ n.choose p := by
    have early : B.split.D1 ⊆ B.order.beforeEl i := fun x hx =>
      (B.order.mem_beforeEl_iff i x).mpr (B.split.order_D1_H x hx i
        (by rw [← B.split.split_union]; exact mem_union_left _ hi))
    have t := priorSave A wf B.order ⟨i,hi⟩ early
    change finrank K (Nij (family a) (B.order.beforeEl i) i p _) ≤ saving A wf B.order i at t
    rw [(inc_eq a _ _ _ _).2] at t
    exact (Nat.add_le_add_left t _).trans_eq (Nat.sub_add_cancel (savedBound A wf B.order i))
  have wit (i : ι) (hi : i ∈ B.split.high) :
      100 * n^5 * k i + n.choose p ≤ 100 * n^5 * n.choose p ∨
      100 * PermExit1P3C.vInc a (B.order.beforeEl i) i p (by omega) ≤ 99 * n.choose p := by
    rcases hw ⟨i,hi⟩ with h|h
    · left
      have t := h.trans (Nat.mul_le_mul_left _ (witnessSave A wf B.order ⟨i,hi⟩))
      have eq : k i + saving A wf B.order i = n.choose p := Nat.sub_add_cancel (savedBound A wf B.order i)
      exact (Nat.add_le_add_left t _).trans_eq (by rw [← Nat.mul_add,eq])
    · exact Or.inr h
  have hR : PermExit1P3C.RRank a B.split.D1 p (by omega) ≤ r + ∑ i ∈ B.split.high, k i :=
    (r_eq a B.split.D1 p _).symm.le.trans (rankKept A wf B.order)
  let elim := elimination B.split (slots L n2) r k ov wit hR
  have eqJ : finrank K (J_phys K n n2) = PermExit1P3C.Jstar K n n2 := (quadEquiv K n n2).finrank_eq.symm
  have jnt : PermExit1P3C.RRank a (B.split.D1 ∪ B.split.H) p (by omega) ≤ PermExit1P3C.Jstar K n n2 * q := by
    rw [← r_eq,← eqJ,hq,← k_eq,← k_eq,← residualRank]
    exact jointBound A _ s.inject.2
  have avg := boardBound A wf (board s)
  rw [eqJ] at avg
  have cost := (Submodule.finrank_mono (error_le B)).trans herr
  have cap := PermExit1P3C.Jstar_le_pow4 K n n2
  refine ⟨?_,jnt⟩
  have bound := PermExit1P3.markGap (board s) (low:=(low:ℝ)) (q:=(q:ℝ))
    (J:=(PermExit1P3C.Jstar K n n2:ℝ)) (err:=(finrank K A.err:ℝ))
    (Rafter:=(PermExit1P3C.RRank a (B.split.D1 ∪ B.split.H) p (by omega):ℝ)) elim
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast cap) (by positivity) (by exact_mod_cast cost) (by exact_mod_cast avg)
    (by exact_mod_cast jnt) rfl
  rw [Nat.cast_add]
  exact bound.1

theorem hooks (L : ι → Parent K n) (h : 2 ≤ n) :
    PermExit1P3C.GrowthAndMarkHooks K n ι L h actualPlan.{u} (slots L h) := {
  growth43_step W loc i nz _ ns α _ ha hj E _ a v w ρ := step L h W loc i nz ns α ha hj E a v w ρ
  markGap_apply := by
    intro p l hp he a B bs q t u low A hi hq ht hu _ hA _ herr
    subst l t u A
    exact mark B bs q low (fun i hx => (hi i hx).2) hq herr }

end Perm86.Merge
