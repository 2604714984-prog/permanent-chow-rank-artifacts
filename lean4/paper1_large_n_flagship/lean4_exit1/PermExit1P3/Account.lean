module

public import PermExit1P3.Order

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset
open scoped Classical

variable {ι : Type*} {n : ℕ} {M : Finset ι}

theorem sourcesStep (l : ℕ) : sources (l+2) = insert l (sources l) := by
  ext j
  simp [sources]
  omega

theorem armTelescope (k c g : ℕ → ℝ) (s l : ℕ) (hs : s ≤ l) (par : s%2=l%2)
    (step : ∀ j ∈ sources l, s ≤ j → g j = k (j+2)-k j-c j) :
    (∑ j ∈ sources l, if s ≤ j then g j else 0) =
    k l-k s-∑ j ∈ sources l, if s ≤ j then c j else 0 := by
  by_cases e : l=s
  · subst l
    have z (f : ℕ → ℝ) : (∑ j ∈ sources s, if s ≤ j then f j else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [ite_eq_right (not_le_of_gt (mem_range.mp (mem_filter.mp hj).1))]
    rw [z g,z c]; ring
  have h : l-2+2=l := by omega
  have eq : sources l = insert (l-2) (sources (l-2)) := by
    simpa only [h] using sourcesStep (l-2)
  have ni : l-2 ∉ sources (l-2) := by simp [sources]
  have le : s ≤ l-2 := by omega
  have ih := armTelescope k c g s (l-2) le (by omega)
    (fun j hj => step j (by rw [eq]; exact mem_insert_of_mem hj))
  have a := step (l-2) (by rw [eq]; simp) le
  rw [h] at a
  rw [eq,sum_insert ni,sum_insert ni,ite_eq_left le,ite_eq_left le,ih,a]
  ring
termination_by l

theorem armLinear (n : ℕ) (a : Bool) (f g : ℕ → ℝ) (d : ℝ) :
    armSum n a (fun j => d*f j - g j) = d*armSum n a f-armSum n a g := by
  simp only [armSum,sum_sub_distrib,mul_sum]

structure Book (n : ℕ) (M : Finset ι) where
  H : ι → ℝ
  c : Finset ι → ℕ → ℝ
  k : Finset ι → ℕ → ℝ
  height : ∀ i ∈ M, 0 ≤ H i ∧ H i ≤ center n
  contact : ∀ E ⊆ M, ∀ j ≤ n, 0 ≤ c E j ∧ c E j ≤ (layer n j)^2
  mono : ∀ E F, E ⊆ F → F ⊆ M → ∀ j ≤ n, k E j ≤ k F j
  contactDelete : ∀ E ⊆ M, ∀ i j, i ≤ j → j ≤ n →
    c E j/(layer n j)^2 ≤ c E i/(layer n i)^2

namespace Book
variable (w : Book n M)

def z (E : Finset ι) (j : ℕ) := w.k E j+w.c E j
def gap (E : Finset ι) (j : ℕ) := (layer n j)^2-w.c E j
def T (E : Finset ι) := ∑ i ∈ E, ((center n:ℝ)-w.H i)
def d (n : ℕ) : ℝ := center n
def Xi (E : Finset ι) :=
  both n (fun j => w.c E j/layer n j) - (w.k E (n/2)+w.k E (endW n true)+w.T E)/d n
def sigma :=
  ((∑ i ∈ M, w.H i)+(d n)^2-w.z M (n/2)-w.z M (endW n true))/d n

structure Pairing : Prop where
  fill : ∀ j ≤ n, w.c M j = (layer n j)^2
  radical : w.z M (n/2)-(d n)^2 ≤ (∑ i ∈ M, w.H i)-w.z M (endW n true)

theorem heightSum : w.T M = M.card * d n - ∑ i ∈ M, w.H i := by
  simp [T,d,sum_sub_distrib]

theorem account51 (win : WWindowBounds n) (pair : w.Pairing) :
    both n (layer n)+d n=G n ∧ (∀ j ≤ n, w.c M j = (layer n j)^2) ∧
    d n*w.sigma = (∑ i ∈ M, w.H i)+(d n)^2-w.z M (n/2)-w.z M (endW n true) ∧
    0 ≤ w.sigma ∧ (G n:ℝ)-M.card = w.Xi M-w.sigma := by
  have hp : 0 < d n := by unfold d; exact_mod_cast win.mass.1
  have r : 0 ≤ w.sigma := div_nonneg (by linarith [pair.radical]) hp.le
  refine ⟨win.mass.2.2,pair.fill,mul_div_cancel₀ _ hp.ne',r,?_⟩
  have s (a : Bool) : armSum n a (fun j => w.c M j/layer n j) = armSum n a (layer n) := by
    apply sum_congr rfl
    intro j hj
    dsimp only
    have l := mem_range.mp (mem_filter.mp hj).1
    have hjn : j ≤ n := by unfold endW at l; split at l <;> omega
    have h : 0 < layer n j := by unfold layer; exact_mod_cast Nat.choose_pos hjn
    rw [pair.fill j hjn]; field_simp
  have e : both n (fun j => w.c M j/layer n j) = both n (layer n) := by
    unfold both; rw [s,s]
  have a : layer n (n/2) = d n := rfl
  have b : layer n (endW n true) = d n := by unfold layer d; rw [win.ends]
  have m : both n (layer n)+d n = G n := win.mass.2.2
  rw [Xi,e,sigma,z,z,w.heightSum,pair.fill _ (by omega),
    pair.fill _ (by unfold endW; simp),a,b,← m]
  field_simp
  ring

def scalar (E : Finset ι) (a : Bool) := armSum n a (fun j => w.gap E j/layer n j)
def remaining (E : Finset ι) := w.scalar E false+w.scalar E true
def kappa (E : Finset ι) (a : Bool) := w.k M (endW n a)-w.k E (endW n a)

theorem splitXi (pair : w.Pairing) (C V : Finset ι) (dis : Disjoint C V) (eq : C ∪ V=M) :
    w.Xi M = w.Xi C+w.remaining C-w.T V/d n-w.kappa C false/d n-w.kappa C true/d n := by
  have t : w.T M = w.T C + w.T V := by
    exact (congrArg w.T eq.symm).trans (sum_union dis)
  have a (i : Bool) : armSum n i (fun j => w.c M j/layer n j) =
      armSum n i (fun j => w.c C j/layer n j) + w.scalar C i := by
    unfold scalar armSum
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    dsimp only
    have l := mem_range.mp (mem_filter.mp hj).1
    have h : j ≤ n := by unfold endW at l; split at l <;> omega
    rw [gap,pair.fill j h]
    ring
  unfold Xi both remaining kappa
  rw [a,a,t,show endW n false = n/2 by rfl]
  ring

end Book
end PermExit1P3
