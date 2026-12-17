module

public import PermExit1P3.Stack
public import PermExit1P3.Support

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset Split44 Book Transport
open scoped Classical
universe u v w z

namespace Transport
variable {ι : Type v} {n : ℕ} {M : Finset ι} {r : Reads ι n} {ord : Split44 r M}
  {w : Book n M} (t : Transport ord w)

theorem endpointsOfZero (h : t.Astar=0) :
    (∀ i ∈ ord.H, t.v i = layer n (primary n)) ∧
    (∀ i ∈ ord.B, t.v i=0 ∧ t.bh i=0) := by
  obtain ⟨ht,hp,hl,_⟩ := t.nonneg
  have a : primary n ≤ n := by simp [primary,endW]; omega
  have b := layerPos a
  have c : 0 < d n := by
    unfold d center
    exact_mod_cast Nat.choose_pos (show n/2 ≤ n by omega)
  have e := div_nonneg (add_nonneg ht hp) b.le
  have f := div_nonneg hl c.le
  unfold Astar at h
  have s : t.theta+t.psi=0 := (div_eq_zero_iff.mp (by linarith :
    (t.theta+t.psi)/layer n (primary n)=0)).resolve_right b.ne'
  have l : t.low=0 := (div_eq_zero_iff.mp (by linarith : t.low/d n=0)).resolve_right c.ne'
  have vh (i) (hi : i ∈ r.hard M) : min (t.v i) (layer n (primary n)-t.v i) ≤ 0 := by
    have ht' : t.theta=0 := by linarith
    rw [← ht']
    exact single_le_sum (f:=fun j => min (t.v j) (layer n (primary n)-t.v j))
      (fun j hj => le_min (t.bounds j hj).1 (sub_nonneg.mpr (t.bounds j hj).2.1)) hi
  constructor
  · intro i hi
    have u : i ∈ r.hard M := by rw [← ord.cover]; simp [hi]
    have k := (t.classify i u).1.mp hi
    have m := vh i u
    rw [min_eq_right (by linarith)] at m
    linarith [(t.bounds i u).2.1]
  · intro i hi
    have u : i ∈ r.hard M := by rw [← ord.cover]; simp [hi]
    have k := (t.classify i u).2.mp hi
    have m := vh i u
    rw [min_eq_left (by linarith)] at m
    have q := single_le_sum (f := fun j => if j ∈ ord.B then t.bh j else 0)
      (fun j hj => by split; exact (t.bounds j hj).2.2.2.2; exact le_rfl) u
    rw [ite_eq_left hi] at q
    change t.bh i ≤ t.low at q
    exact ⟨le_antisymm m (t.bounds i u).1,le_antisymm (q.trans_eq l) (t.bounds i u).2.2.2.2⟩

theorem hitFull (a : t.Data) (len : M.card=G n) :
    w.gap (r.whole M) (primary n)=0 := by
  obtain ⟨_,_,_,x,_,z,_⟩ := t.tailEmptyW a len
  have c := a.margin.cost.boards
  have h := (t.mark24 c a.major).before
  rw [Reads.before,x,empty_union,z,(t.zeroQW a len).2.2,zero_div,add_zero,mul_zero] at h
  have p : 0 < d n := by unfold d; exact_mod_cast c.window.mass.1
  rw [div_le_iff₀ p,zero_mul] at h
  have k : primary n ≤ n := by simp [primary,endW]; omega
  exact le_antisymm h (sub_nonneg.mpr (w.contact _ (filter_subset ..) _ k).2)

end Transport

variable {ι : Type v} [Fintype ι] {K : Type u} [Field K] {Parent : Type w}
  {V : Type z} [AddCommGroup V] [Module K V] {n : ℕ} {U : P3UpstreamInterface}
  {term : Parent → V} {target : V} {L : ι → Parent} {weight : ι → K}

omit [Fintype ι] in
theorem lowerM {M : Finset ι} (F : Realization U n term target L K)
    (run : WRun U n term target L weight M)
    (cols : ColumnInput K (F.ledger run) (C F.reads M)) :
    G n ≤ M.card ∧ ∀ ord : Split44 F.reads M, ∀ γ : Fin n → K,
      let t := F.transport run ord
      t.budget ≤ 0 ∧ t.B68 (cols.maps γ)=d n*(t.budget-1) ∧ t.B68 (cols.maps γ) ≤ -d n :=
  ⟨supportBound F run,fun ord γ =>
    ((F.transport run ord).lowerAtOrder (F.input run ord) (cols.maps γ) (cols.laws γ)).2⟩

theorem handoffW (F : Realization U n term target L K) (num : NumericM U n)
    (ht : ∑ i, weight i • term (L i) = target) (len : Fintype.card ι = G n) :
    ∃ run : WRun U n term target L weight univ, ∃ ord : Split44 F.reads univ,
    let D := F.reads.whole univ
    let w := F.ledger run
    let t := F.transport run ord
    ord.enum = D.toList ++ (ord.H ++ ord.B) ∧ ord.enum.Nodup ∧ ord.enum.toFinset = univ ∧
    (primary n+2=endW n true ∧ 5 ≤ primary n ∧ n-primary n=n/2+2) ∧
    (∀ i, i ∈ D ↔ F.reads.full i) ∧ w.gap D (primary n)=0 ∧
    (∀ i ∈ ord.H, t.v i = layer n (primary n)) ∧
    (∀ i ∈ ord.B, t.v i=0 ∧ t.bh i=0) ∧
    w.Xi univ=w.sigma ∧ 0 ≤ w.sigma ∧ both n (layer n)+d n=G n ∧
    (∀ j ≤ primary n, F.board j ≤ F.ranks univ j) ∧
    LinearIndependent K (fun i => term (L i)) ∧ ∀ i, weight i ≠ 0 ∧ term (L i) ≠ 0 := by
  have supp := equalitySupportW F num ht len
  let run : WRun U n term target L weight univ := ⟨num,ht,fun i _ => supp.2 i⟩
  obtain ⟨ord,nd,cover,full⟩ := partition44 F.reads univ num.1
  let w := F.ledger run
  let t := F.transport run ord
  have a := F.input run ord
  have e : (univ : Finset ι).card=G n := by rw [card_univ,len]
  obtain ⟨v,c,_,x,_,z,xi⟩ := t.tailEmptyW a e
  have s := (t.emptySmallW a e).2
  have h := t.endpointsOfZero z
  have b := a.margin.cost.boards
  have ac := w.account51 b.window a.pair
  refine ⟨run,ord,?_,nd,cover,⟨b.main.1,num.2.2.2.2.2.2.2,b.main.2⟩,
    by simpa using full,t.hitFull a e,h.1,h.2,?_,ac.2.2.2.1,ac.1,?_,supp⟩
  · simp [Split44.enum,x,s,v]
  · exact (congrArg w.Xi c.symm).trans xi
  · intro j hj
    exact boardInclusion F run ord j (hj.trans (by simp [primary,endW]; omega))

end PermExit1P3
