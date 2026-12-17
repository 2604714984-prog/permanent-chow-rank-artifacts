module

public import PermExit1P2.GoodFlags

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable {s : ℕ}

def Cursor.reserveSet (v : Cursor K n s) (L : Parent K n) (cfg : TreeConfig n) :=
  v.R ∪ openingUnion L cfg (cfg.opening-v.clock) v

theorem nextClock (v : Cursor K n s) (cfg : TreeConfig n) (ξ : Flags n) (b : Bool) :
    (v.next L cfg ξ (fun _ => b)).clock = v.clock+1 := by
  unfold Cursor.next
  split <;> rfl

theorem nextRead (v : Cursor K n s) (cfg : TreeConfig n) (ξ : Flags n) (b : Bool)
    (i : Fin n) (hi : i ∈ v.free) (a : v.decideAction L cfg ξ = .read i) :
    v.next L cfg ξ (fun _ => b) = v.read i hi b L cfg := by
  unfold Cursor.next
  split <;> grind


theorem nextSkip (v : Cursor K n s) (cfg : TreeConfig n) (ξ : Flags n) (b : Bool)
    (i : Fin n) (hi : i ∈ v.free) (a : v.decideAction L cfg ξ = .skip i) :
    v.next L cfg ξ (fun _ => b) = v.skip i hi := by
  unfold Cursor.next
  split <;> grind


theorem nextReserve (v : Cursor K n s) (cfg : TreeConfig n) (ξ : Flags n) (b : Bool)
    (live : forcedMean L v.R cfg.rates.ρ ≤ cfg.rates.stop)
    (hf : v.free.Nonempty) (ht : v.clock < cfg.opening+trialLimit n) :
    (v.next L cfg ξ (fun _ => b)).reserveSet L cfg ⊆ v.reserveSet L cfg ∪ ξ := by
  let i := v.choose hf
  have hi := (v.strategy hf).1
  have decide : ∀ η, v.decideAction L cfg η =
      if v.clock < cfg.opening ∨ i ∈ η then .read i else .skip i := by
    intro η
    simp only [Cursor.decideAction,ht,live,and_self,ite_true,hf,dite_true,i]
  unfold Cursor.reserveSet
  rw [nextClock]
  by_cases h : v.clock < cfg.opening
  · have eq : ∀ η, v.next L cfg η (fun _ => b) = v.read i hi b L cfg := by
      intro η
      have a : v.decideAction L cfg η = .read i := by rw [decide,ite_eq_left (Or.inl h)]
      exact nextRead v cfg η b i hi a
    rw [eq ξ,show cfg.opening-v.clock=cfg.opening-(v.clock+1)+1 by omega,openingUnion,dite_eq_left hf]
    apply Subset.trans _ subset_union_left
    apply union_subset
    · exact insert_subset (mem_union_right _ (mem_insert_self _ _)) subset_union_left
    · apply Subset.trans _ subset_union_right
      apply Subset.trans _ (subset_insert _ _)
      rw [← eq ∅]
      cases b
      · exact subset_union_right
      · exact subset_union_left
  · rw [Nat.sub_eq_zero_of_le (by omega : cfg.opening ≤ v.clock+1),
      Nat.sub_eq_zero_of_le (by omega : cfg.opening ≤ v.clock)]
    simp only [openingUnion,union_empty]
    by_cases mem : i ∈ ξ
    · have a : v.decideAction L cfg ξ = .read i := by rw [decide,ite_eq_left (Or.inr mem)]
      rw [nextRead v cfg ξ b i hi a]
      exact insert_subset (mem_union_right _ mem) subset_union_left
    · have a : v.decideAction L cfg ξ = .skip i := by rw [decide,ite_eq_right (not_or.mpr ⟨h,mem⟩)]
      rw [nextSkip v cfg ξ b i hi a]
      exact subset_union_left

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {src : P2NumericInterface}
    {e : EndPlan src} {r : TreeScale n e} {q : SelectScale n e}

def ReadTree.openSites (tree : ReadTree A B r.config) :=
  openingUnion L r.config r.opening.data.T tree.root

theorem ReadTree.siteCount (tree : ReadTree A B r.config) :
    tree.openSites.card ≤ 2^r.opening.data.T-1 := openingSize _ _ _ _

theorem ReadTree.timeInfo (tree : ReadTree A B r.config) {ξ t v}
    (hv : (tree.flow ξ).reached t v) (ht : t < r.T) :
    v.clock=t ∧ v.R.card+v.skips.card ≤ t ∧ v.free.Nonempty := by
  obtain ⟨hc,h⟩ := (tree.flow ξ).reachedTime (by simp [flow,root]) hv
  refine ⟨hc,h,?_⟩
  have a : (v.R ∪ v.skips).card < (univ : Finset (Fin n)).card := by
    rw [card_union_of_disjoint v.disjoint,card_univ,Fintype.card_fin]
    exact h.trans_lt (ht.trans r.config.horizon)
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card a
  exact ⟨i,mem_compl.mpr hi⟩

theorem ReadTree.goodLive (tree : ReadTree A B r.config) {ξ : Flags n}
    (good : Good r L tree.openSites ξ) {t v}
    (hv : (tree.flow ξ).reached t v) (ht : t ≤ r.T) :
    v.reserveSet L r.config ⊆ tree.openSites ∪ ξ ∧
    forcedMean L v.R r.rates.ρ ≤ r.rates.stop := by
  have g : ∀ w : Cursor K n A.s, w.reserveSet L r.config ⊆ tree.openSites ∪ ξ →
      forcedMean L w.R r.rates.ρ ≤ r.rates.stop := fun _ h =>
    (forcedMono L (subset_union_left.trans h) ⟨r.rateRange.1.le,r.rateRange.2.le⟩).trans good
  induction t generalizing v with
  | zero =>
    rw [Flow.reached] at hv
    subst v
    have h : tree.root.reserveSet L r.config ⊆ tree.openSites ∪ ξ := by
      simp only [Cursor.reserveSet,root,Nat.sub_zero,empty_union]
      exact subset_union_left
    exact ⟨h,g _ h⟩
  | succ t ih =>
    obtain ⟨w,b,hw,rfl⟩ := hv
    obtain ⟨a,d⟩ := ih hw (by omega)
    obtain ⟨hc,_,hf⟩ := tree.timeInfo hw ht
    have u : w.clock < r.config.opening+trialLimit n := hc ▸ ht
    have h := (nextReserve w r.config ξ b d hf u).trans (union_subset a subset_union_right)
    exact ⟨h,g _ h⟩
