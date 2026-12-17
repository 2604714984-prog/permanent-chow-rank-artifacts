module

public import PermExit1.F3Footprints

set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace PermExit1.F3
open Finset MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

theorem fifthOccurs (o : Bool) (i j : Fin n) (s : Fin 5 → Fin n) (ij : i ≠ j) (hs : Function.Injective s) :
    occursAt ![orient o i (s 0),orient o i (s 1),orient o j (s 2),orient o i (s 3),orient o j (s 4)] (fifthForm K o i j (s 0) (s 1) (s 2) (s 3) (s 4)) := by
  let w0 : Fin 5 → Cell n := ![orient o i (s 0),orient o i (s 1),orient o j (s 2),orient o i (s 3),orient o j (s 4)]
  let w1 : Fin 5 → Cell n := ![orient o i (s 0),orient o i (s 2),orient o j (s 1),orient o i (s 3),orient o j (s 4)]
  let w2 : Fin 5 → Cell n := ![orient o i (s 0),orient o i (s 1),orient o j (s 2),orient o i (s 4),orient o j (s 3)]
  let w3 : Fin 5 → Cell n := ![orient o i (s 0),orient o i (s 2),orient o j (s 1),orient o i (s 4),orient o j (s 3)]
  have eq : fifthForm K o i j (s 0) (s 1) (s 2) (s 3) (s 4) =
      plainWord K w0 - plainWord K w1 - plainWord K w2 + plainWord K w3 := by
    simp [fifthForm,minorTwo,plainWord,Fin.prod_univ_succ,w0,w1,w2,w3]
    ring
  have es1 : score w0 = score w1 := by
    cases o <;> simp [score,cellWeight,orient,Fin.sum_univ_succ,w0,w1] <;> ring
  have ef1 : footprint w0 = footprint w1 := by
    cases o <;> apply Prod.ext <;> ext u <;>
      simp [footprint,Fin.exists_fin_succ,orient,w0,w1] <;> tauto
  have es2 : score w0 = score w2 := by
    cases o <;> simp [score,cellWeight,orient,Fin.sum_univ_succ,w0,w2] <;> ring
  have ef2 : footprint w0 = footprint w2 := by
    cases o <;> apply Prod.ext <;> ext u <;>
      simp [footprint,Fin.exists_fin_succ,orient,w0,w2] <;> tauto
  have es3 : score w0 = score w3 := by
    cases o <;> simp [score,cellWeight,orient,Fin.sum_univ_succ,w0,w3] <;> ring
  have ef3 : footprint w0 = footprint w3 := by
    cases o <;> apply Prod.ext <;> ext u <;>
      simp [footprint,Fin.exists_fin_succ,orient,w0,w3] <;> tauto
  rw [eq]
  constructor
  · intro v hv
    change ∀ k, precedes (v k) (w0 k) at hv
    have z1 := termAlt 1 hv es1 (by
      cases o <;> simp [w0,w1,Fin.forall_fin_succ,orient,ij,hs.eq_iff])
    have z2 := termAlt 3 hv es2 (by
      cases o <;> simp [w0,w2,Fin.forall_fin_succ,orient,ij,hs.eq_iff])
    have z3 := termAlt 1 hv es3 (by
      cases o <;> simp [w0,w3,Fin.forall_fin_succ,orient,ij,hs.eq_iff])
    simp only [map_add,map_sub,z1,z2,z3,add_zero,sub_zero]
    exact acceptWord hv
  · intro b v hv le ne
    change score b ≤ score w0 at le
    change footprint b ≠ footprint w0 at ne
    simp only [map_add,map_sub,termOff hv le ne (rfl : footprint w0 = footprint w0) rfl,
      termOff hv le ne ef1 es1,
      termOff hv le ne ef2 es2,
      termOff hv le ne ef3 es3,add_zero,sub_zero]

def quint (o : Bool) (i j : Fin n) (s : Fin 5 → Fin n) :=
  ![orient o i (s 0),orient o i (s 1),orient o j (s 2),orient o i (s 3),orient o j (s 4)]

theorem quinticRep {L : Parent K n} (n2 : 2 ≤ n) (hd : 5 ≤ n)
    (o : Bool) (i j : Fin n) (s : Fin 5 → Fin n) (ij : i ≠ j) (hs : Function.Injective s)
    (p : ∀ t, quint o i j s t ∈ leaders (factorSpace L)) :
    represented L n2 hd (quint o i j s) :=
  ⟨p,⟨_,fifthDegree o i j (s 0) (s 1) (s 2) (s 3) (s 4)⟩,fifthInSpace n2 L hd o i j _ _ _ _ _,
    fifthOccurs o i j s ij hs⟩

end PermExit1.F3
