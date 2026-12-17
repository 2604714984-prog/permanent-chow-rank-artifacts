module

public import PermExit1P3.Account

@[expose] public section
noncomputable section
namespace PermExit1P3

open Book Finset
variable {ι : Type*} {M : Finset ι} {n : ℕ}

theorem batchTelescope (w : Book n M) (win : WWindowBounds n) (a : Bool) (s : ℕ)
    (hs : s ∈ sources (endW n a)) (E F Q : Finset ι)
    (v b : ι → ℕ → ℝ)
    (inputs : ∀ j ≤ n, ∑ i ∈ Q, v i j = w.k F j-w.k E j+(w.c F j-w.c E j))
    (outputs : ∀ j ≤ n, ∑ i ∈ Q, b i j = w.k F j-w.k E j) :
    (∑ j ∈ sources (endW n a), if s ≤ j then
        ∑ i ∈ Q, (b i (j+2)/layer n (j+2)-v i j/layer n j) else 0) =
      (w.k F (endW n a)-w.k E (endW n a))/d n - (w.k F s-w.k E s)/layer n s -
      ∑ j ∈ sources (endW n a), if s ≤ j then (w.c F j-w.c E j)/layer n j else 0 := by
  have hl : layer n (endW n a) = d n := by
    cases a
    · rfl
    · unfold layer d; rw [win.ends]
  let k := fun j => (w.k F j-w.k E j)/layer n j
  let c := fun j => (w.c F j-w.c E j)/layer n j
  let g := fun j => ∑ i ∈ Q, (b i (j+2)/layer n (j+2)-v i j/layer n j)
  have e (j) (hj : j ∈ sources (endW n a)) (_ : s ≤ j) : g j = k (j+2)-k j-c j := by
    have h := mem_range.mp (mem_filter.mp hj).1
    have p := (mem_filter.mp hj).2
    have le : j+2 ≤ n := by
      have t : endW n a ≤ n := by unfold endW; split <;> omega
      omega
    unfold g k c
    simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul,outputs _ le, inputs _ (by omega : j ≤ n)]
    ring
  have t := armTelescope k c g s (endW n a)
    (mem_range.mp (mem_filter.mp hs).1).le (mem_filter.mp hs).2 e
  unfold k at t
  rw [hl] at t
  exact t

end PermExit1P3
