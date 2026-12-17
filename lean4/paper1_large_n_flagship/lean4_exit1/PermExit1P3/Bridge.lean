module

public import PermExit1P3.Budget
public import PermExit1P3.RankSum
public import PermExit1P3.Switch
public import PermExit1P3.Eventual

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset Book Split44 Transport
open scoped Classical
universe u v w z
variable {ι : Type v} {n : ℕ} {M : Finset ι} {r : Reads ι n} {ord : Split44 r M}
  {w : Book n M} {K : Type u} [Field K] {V : Type z} [AddCommGroup V] [Module K V]
  {U : P3UpstreamInterface}

structure PhysicalPosition (U : P3UpstreamInterface) (t : Transport ord w) (i : ι) where
  band : Bands n
  ends : band.left = endW n false ∧ band.right = endW n true
  pos : Position band
  parent : LocalInput.{u} U n
  lifts : Lifts parent pos
  tied : pos.P = t.gain i ∧ t.fee i = pos.A ∧ 0 ≤ pos.M

theorem chargePosition (h : LocalNumeric (chosenPlan U) n) {t : Transport ord w}
    {i : ι} (p : PhysicalPosition U t i) : t.fee i ≤ 100*(n:ℝ)^2*t.gain i := by
  have j := (bothBands h p.parent p.pos p.lifts).2.2
  rw [p.tied.2.1,← p.tied.1]
  exact le_trans (by linarith [p.tied.2.2,p.pos.bounds.1] : p.pos.A ≤
    p.pos.B+p.pos.M+p.pos.A) (j.1.trans j.2)

structure PhysicalProjection (K : Type u) [Field K] (t : Transport ord w) where
  Rdag : ℝ
  err : ℝ
  elim : HighElimination ord.H.toFinset n (primary n)
    (w.gap (r.before M) (primary n)) Rdag t.theta t.psi
  matching : ∀ i ∈ ord.H, elim.v i=t.v i ∧ elim.b i=t.bp i
  positive : 0 ≤ err
  error : err ≤ t.J*t.theta+t.low+q r w
  boards : BoardRead n (primary n) Rdag t.J err
  joint : w.gap (A₁ r M) (primary n) ≤ t.J*q r w
  trueRank : ι → ℝ
  ambient : ℕ
  compressed : ℕ
  projection : (Fin ambient → K) →ₗ[K] (Fin compressed → K)
  source : (ambient:ℝ) = ∑ i ∈ ord.H.toFinset, trueRank i
  image : (Module.finrank K (LinearMap.range projection):ℝ) = ∑ i ∈ ord.H.toFinset, t.v i

def PhysicalProjection.kernel {t : Transport ord w} (b : PhysicalProjection K t) : ℝ :=
  Module.finrank K (LinearMap.ker b.projection)

theorem PhysicalProjection.bound {t : Transport ord w} (b : PhysicalProjection K t) :
    b.kernel = ∑ i ∈ ord.H.toFinset, (b.trueRank i-t.v i) := by
  have h := b.projection.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at h
  rw [sum_sub_distrib,← b.source,← b.image,kernel,eq_sub_iff_add_eq]
  exact_mod_cast (by omega : Module.finrank K (LinearMap.ker b.projection) +
    Module.finrank K (LinearMap.range b.projection) = b.ambient)

structure UpstreamRun (U : P3UpstreamInterface) (weight : ι → K) (t : Transport ord w)
    (Z : Finset ι → ℕ → Submodule K V) (P : ℕ → Submodule K V) where
  pair : w.Pairing
  positions : ∀ i ∈ r.hard M, PhysicalPosition.{u,v} U t i
  projection : PhysicalProjection K t
  batches : t.BatchRanks
  smallRanks : SmallRanks r w
  operators : Type u
  [add : AddCommGroup operators]
  [modK : Module K operators]
  switch : TailMaps w (C r M) (r.tail M) weight operators V
  spaces : switch.Z = Z (r.tail M) (n/2+2) ∧ switch.P = P (n/2+2)
  width : w.c (r.tail M) (cut n) ≤ (r.tail M).card*((Nat.pred (n/2+cut n)).choose (cut n):ℝ)
  height : ∀ i ∈ r.tail M, w.H i ≤ d n/2

def UpstreamRun.data {weight : ι → K} {t : Transport ord w}
    {Z : Finset ι → ℕ → Submodule K V} {P : ℕ → Submodule K V}
    (u : UpstreamRun U weight t Z P) (num : NumericM U n) : t.Data := by
  let b := u.projection
  let _ := u.add
  let _ := u.modK
  let _ := u.switch.finite
  refine ⟨num.2.2.1,u.pair,⟨b.Rdag,b.err,b.elim,b.positive,b.error,b.boards,b.joint,
    b.trueRank,b.kernel,b.bound,fun i hi => chargePosition num.2.1 (u.positions i hi)⟩,
    u.batches,u.smallRanks,⟨u.switch.split,?_,u.width,u.height⟩⟩
  rw [← u.switch.gap,← u.switch.contact]
  exact_mod_cast Submodule.finrank_mono (switchOnce u.switch)

theorem splitOther (n : ℕ) (h : n%4 ≠ 0) :
    n.choose (markedEnd n)=center n ∧
      TailCoeff n (n.choose (markedEnd n))=TailCoeff n (center n) := by
  have e : n.choose (markedEnd n)=center n := by
    unfold markedEnd center
    rw [ite_eq_right h]
    split
    · exact Nat.choose_symm_of_eq_add (by omega)
    · rfl
  exact ⟨e,by rw [e]⟩

end PermExit1P3
