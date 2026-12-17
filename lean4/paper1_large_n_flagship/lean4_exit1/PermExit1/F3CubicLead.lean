module

public import PermExit1.F3Footprints

set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace PermExit1.F3
open Finset MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

theorem detOccurs (r s : Fin 3 → Fin n) (hr : Function.Injective r) (hs : Function.Injective s) :
    occursAt ![(r 0,s 0),(r 1,s 1),(r 2,s 2)] (det3 K false r s) := by
  let w0 : Fin 3 → Cell n := ![(r 0,s 0),(r 1,s 1),(r 2,s 2)]
  let w1 : Fin 3 → Cell n := ![(r 0,s 1),(r 1,s 2),(r 2,s 0)]
  let w2 : Fin 3 → Cell n := ![(r 0,s 2),(r 1,s 0),(r 2,s 1)]
  let w3 : Fin 3 → Cell n := ![(r 0,s 2),(r 1,s 1),(r 2,s 0)]
  let w4 : Fin 3 → Cell n := ![(r 0,s 0),(r 1,s 2),(r 2,s 1)]
  let w5 : Fin 3 → Cell n := ![(r 0,s 1),(r 1,s 0),(r 2,s 2)]
  have eq : det3 K false r s =
      plainWord K w0 + plainWord K w1 + plainWord K w2 -
        plainWord K w3 - plainWord K w4 - plainWord K w5 := by
    simp [det3,orient,minorTwo,plainWord,Fin.prod_univ_succ,w0,w1,w2,w3,w4,w5]
    ring
  have es1 : score w0 = score w1 := by
    simp [score,cellWeight,Fin.sum_univ_succ,w0,w1]; ring
  have ef1 : footprint w0 = footprint w1 := by
    apply Prod.ext <;> ext u <;>
      simp [footprint,Fin.exists_fin_succ,w0,w1]
    tauto
  have es2 : score w0 = score w2 := by
    simp [score,cellWeight,Fin.sum_univ_succ,w0,w2]; ring
  have ef2 : footprint w0 = footprint w2 := by
    apply Prod.ext <;> ext u <;>
      simp [footprint,Fin.exists_fin_succ,w0,w2]
    tauto
  have es3 : score w0 = score w3 := by
    simp [score,cellWeight,Fin.sum_univ_succ,w0,w3]; ring
  have ef3 : footprint w0 = footprint w3 := by
    apply Prod.ext <;> ext u <;>
      simp [footprint,Fin.exists_fin_succ,w0,w3]
    tauto
  have es4 : score w0 = score w4 := by
    simp [score,cellWeight,Fin.sum_univ_succ,w0,w4]; ring
  have ef4 : footprint w0 = footprint w4 := by
    apply Prod.ext <;> ext u <;>
      simp [footprint,Fin.exists_fin_succ,w0,w4]
    tauto
  have es5 : score w0 = score w5 := by
    simp [score,cellWeight,Fin.sum_univ_succ,w0,w5]; ring
  have ef5 : footprint w0 = footprint w5 := by
    apply Prod.ext <;> ext u <;>
      simp [footprint,Fin.exists_fin_succ,w0,w5]
    tauto
  rw [eq]
  constructor
  · intro v hv
    change ∀ k, precedes (v k) (w0 k) at hv
    have z1 := termAlt 0 hv es1 (by
      simp [w0,w1,Fin.forall_fin_succ,hr.eq_iff,hs.eq_iff])
    have z2 := termAlt 0 hv es2 (by
      simp [w0,w2,Fin.forall_fin_succ,hr.eq_iff,hs.eq_iff])
    have z3 := termAlt 0 hv es3 (by
      simp [w0,w3,Fin.forall_fin_succ,hr.eq_iff,hs.eq_iff])
    have z4 := termAlt 1 hv es4 (by
      simp [w0,w4,Fin.forall_fin_succ,hr.eq_iff,hs.eq_iff])
    have z5 := termAlt 0 hv es5 (by
      simp [w0,w5,Fin.forall_fin_succ,hr.eq_iff,hs.eq_iff])
    simp only [map_add,map_sub,z1,z2,z3,z4,z5,add_zero,sub_zero]
    exact acceptWord hv
  · intro b v hv le ne
    change score b ≤ score w0 at le
    change footprint b ≠ footprint w0 at ne
    simp only [map_add,map_sub,termOff hv le ne (rfl : footprint w0 = footprint w0) rfl,
      termOff hv le ne ef1 es1,
      termOff hv le ne ef2 es2,
      termOff hv le ne ef3 es3,
      termOff hv le ne ef4 es4,
      termOff hv le ne ef5 es5,add_zero,sub_zero]

theorem cubicRep {L : Parent K n} (n2 : 2 ≤ n) (hd : 3 ≤ n)
    (a : Fin 3 → Cell n) (p : ∀ i, a i ∈ leaders (factorSpace L)) (h : distinctRowsCols a) :
    represented L n2 hd a := by
  let r := Prod.fst ∘ a
  let s := Prod.snd ∘ a
  obtain ⟨v,e,hv⟩ := detInSpace n2 L hd false r s
  refine ⟨p,v,hv,?_⟩
  rw [e]
  have eq : ![(r 0,s 0),(r 1,s 1),(r 2,s 2)] = a := by funext i;fin_cases i <;> rfl
  exact eq ▸ (detOccurs (K := K) r s h.1 h.2)

end PermExit1.F3
