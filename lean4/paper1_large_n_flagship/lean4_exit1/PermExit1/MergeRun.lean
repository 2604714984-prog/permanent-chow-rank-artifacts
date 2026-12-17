module

public import PermExit1.MergeBatch

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge.W
open PermExit1 F4_0 Finset Module LinearMap PermExit1P3
open scoped Classical
universe u v
variable {K : Type u} [Field K] [CharZero K] {n j : ℕ} {ι : Type v} [Fintype ι]
  (L : ι → Parent K n) (h : 2 ≤ n)


open Book Split44 Transport
variable {M : Finset ι} {w : ι → K} {U : P3UpstreamInterface}

omit [Fintype ι] in
theorem vacant {r : Reads ι n} (s : Sections r M) (o : Split44 r M) :
    o.H = [] ∧ o.B = [] := by
  have e : o.H ++ o.B = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    have m := List.mem_toFinset.mpr hi
    rw [o.cover,s.hard] at m
    simp at m
  simpa using e

def transit (s : Sections (reads L h) M) (o : Split44 (reads L h) M) :
    Transport o (ledger L h M) where
  v i := (reads L h).v M i
  bp i := bInc L h M i (primary n) (by unfold primary endW; simp; omega)
  bh i := bInc L h M i (endW n true) (by simp [endW])
  gain _ := 0
  J := finrank K (J_phys K n h)
  bounds := by simp [s.hard]
  readsAt := by simp [(vacant s o).1,(vacant s o).2]
  cap := by
    have eq := (quadEquiv K n h).finrank_eq.symm
    have b := PermExit1P3C.Jstar_le_pow4 K n h
    exact ⟨by positivity,by exact_mod_cast eq.le.trans b⟩

theorem batch (hn : 3 ≤ n) (full : Full L hn M) (s : Sections (reads L h) M)
    (o : Split44 (reads L h) M) (p : (ledger L h M).Pairing) : (transit L h s o).BatchRanks := by
  have e := zeroBudget L h M
  refine ⟨fullInput L h hn full,⟨?_⟩,?_,?_,?_⟩
  · simp [Transport.E,s.hard,s.first,s.before,lateSum,arrow]
  · rw [s.middle]; exact widthZero L h M
  · have b := p.radical
    rw [show (ledger L h M).z M (endW n true) = (ledger L h M).k M (endW n true) +
        (ledger L h M).c M (endW n true) from rfl,p.fill _ (by simp [endW]),
      show layer n (endW n true) = d n by
        unfold layer d center; simp [endW,Nat.choose_symm (Nat.div_le_self n 2)]] at b
    simp only [s.middle,sdiff_empty,(e _).2.1,sub_zero,sum_empty]
    linarith
  · simp [s.middle,(e _).2.2]

def projection (s : Sections (reads L h) M) (o : Split44 (reads L h) M)
    (p : (ledger L h M).Pairing) : PhysicalProjection K (transit L h s o) := by
  let t := transit L h s o
  have high := (vacant s o).1
  have gap : (ledger L h M).gap M (primary n) = 0 := by
    rw [Book.gap,p.fill (primary n) (by unfold primary endW; simp;omega),sub_self]
  have q0 : q (reads L h) (ledger L h M) = 0 := by rw [q,s.first,sub_self]
  have g : (ledger L h M).gap ((reads L h).before M) (primary n) = 0 := by rw [s.before,gap]
  let z : HighElimination o.H.toFinset n (primary n)
      ((ledger L h M).gap ((reads L h).before M) (primary n)) 0 t.theta t.psi := {
    v := t.v
    b := t.bp
    kept _ := 0
    cap := by simp [high]
    overlap := by simp [high]
    witness := by simp [high]
    rankStep := by simp [g,high]
    increments := by simp [g,high]
    high := by simp [Transport.theta,high,s.hard]
    distance := by simp [Transport.psi,high,s.hard] }
  exact {
    Rdag := 0
    err := 0
    elim := z
    matching := by simp [high]
    positive := le_rfl
    error := by simp [Transport.theta,Transport.low,s.hard,q0]
    boards := ⟨fun _ => 0,by simp,by simp⟩
    joint := by simp [s.first,gap,q0]
    trueRank i := Htrue (L i) (primary n) (by unfold primary endW; simp;omega)
    ambient := 0
    compressed := 0
    projection := 0
    source := by simp [high]
    image := by simp [high] }

def tailDomain (M : Finset ι) := IF L (C (reads L h) M) (primary n)
  (by unfold primary endW; simp;omega)

def actOn (M : Finset ι) (P : Poly K n) : tailDomain L h M →ₗ[K] Poly K n :=
  (act.flip P).comp ((opSpace K n (primary n)).subtype.comp (tailDomain L h M).subtype)

def tailMaps (u : Run U L w M) (s : Sections (reads L h) M)
    (p : (ledger L h M).Pairing) :
    TailMaps (ledger L h M) (C (reads L h) M) ((reads L h).tail M) w
      (tailDomain L h M) (Poly K n) := by
  have last (i : ι) (hi : i ∈ C (reads L h) M) (x : tailDomain L h M) :
      actOn L h M (weightedTerm (L i)) x = 0 :=
    (mem_IF L _ _ _ x.val).mp x.property i hi
  have actEq (x : tailDomain L h M) : actOn L h M (target K n).val x =
      ∑ i ∈ M, w i • actOn L h M (weightedTerm (L i)) x := by
    change act x.val.val (target K n).val = _
    rw [← u.table,map_sum]
    simp only [map_smul]
    rfl
  have z : actOn L h M (target K n).val = 0 := by
    ext1 x
    rw [actEq]
    exact sum_eq_zero (fun i hi => by rw [last i (s.last.symm ▸ hi),smul_zero])
  let _ := boardFinite K n (n/2+2)
  exact {
    target := actOn L h M (target K n).val
    parent i := actOn L h M (weightedTerm (L i))
    Z := ranks L ((reads L h).tail M) (n/2+2)
    P := boardAt K n (n/2+2)
    finite := by infer_instance
    split := by simp [s.tail,s.last]
    action := actEq
    vanish := last
    tail := by simp [s.tail]
    board := by simp [z]
    gap := by
      rw [s.last,Book.gap,p.fill _ (by unfold primary endW; simp;omega)]
      simp [z]
    contact := by
      have hn := u.num.1
      rw [inf_comm]
      exact boardContact L h M _ (by omega) }

end Perm86.Merge.W
