module

public import PermExit1.F4Connect
public import PermExit1.F4Lines
public import PermExit1.F4Project

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_T.T
open Finset Module LinearMap PermExit1.F4_0
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable [Fintype ι] [CharZero K] {L : ι → Parent K n} {n3 : 3 ≤ n} {D : Finset ι}

theorem oneSource (f3 : DoubleShadow n) (full : Full L n3 D)
    (first : First L n3 D 1 (by omega)) (sp : Span L n3 D) :
    kRank L (by omega) D 3 n3 = n * n.choose 3 ∧
    ∃ B ⊆ D, B.card = n ∧ BasisBlocks L n3 B ∧
      IF L B 1 (by omega) = IF L D 1 (by omega) ∧
      IP K n 3 n3 ⊓ IF L B 3 n3 = IP K n 3 n3 ⊓ IF L D 3 n3 ∧
      InvertibleEdges L (by omega) B D ∧ SameOnEdges L (by omega) B D := by
  obtain ⟨B,sub,hc,bb,e₁,e₃⟩ := extract_blocks f3 full first sp
  have hi := invertible_edges f3 full first sub bb
  refine ⟨?_,B,sub,hc,bb,e₁,e₃,hi,edge_same full sub hi e₃⟩
  have he := normalized f3 full first D (Subset.rfl)
  rw [span_z sp] at he
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n)
  rw [he];ring

theorem commonKernel (f3 : DoubleShadow n) (nz : ∀ i t, L i t ≠ 0) (full : Full L n3 D)
    (p l : ℕ) (hp : 2 ≤ p ∧ p+2 = l ∧ l ≤ n ∧ p < n)
    (hit : loss L (by omega) D p (by omega) = 0)
    (first : First L n3 D (l%2) (by omega)) : Same L n3 D := by
  obtain ⟨ne,sp,inc⟩ := contact L n3 D p (by omega) hit
  have hf (j) (hj : j+2 ≤ n) (he : l%2 = j) : First L n3 D j hj := by subst j; exact first
  rcases Nat.mod_two_eq_zero_or_one l with h|h
  · have e : First L n3 D 0 (by omega) := hf _ _ h
    exact (zeroSource L n3 nz D full ne e).2
  · have e : First L n3 D 1 (by omega) := hf _ _ h
    obtain ⟨_,B,sub,_,bb,_,_,_,edges⟩ := oneSource f3 full e sp
    exact propagate (no_split full bb sub (inc 2 (by omega) hp.1)) edges

end PermExit1.F4_T.T
