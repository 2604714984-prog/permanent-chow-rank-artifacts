import PMark
import PDirectOrder
import PermExit1P3.Eventual
/-! Removing unused terms before the scalar argument and restoring the
original index set. The deletion also covers a zero slot or a zero weight. -/
noncomputable section
namespace Paper1.Direct
open PermExit1P3 PermExit1 Perm86.Merge Perm86.Merge.W Finset
open scoped Classical
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v} [Fintype ι]
    {L : ι → Parent K n} {w : ι → K}

theorem trim (ht : TrueTable w L) :
    ∃ S : Finset ι, TrueTable (fun i : S => w i) (fun i : S => L i) ∧
       ∀ i : S, w i ≠ 0 ∧ (∀ j, L i j ≠ 0) := by
  let S := univ.filter (fun i => w i • term (L i) ≠ 0)
  refine ⟨S,?_,?_⟩
  · change (∑ i : S, w i • term (L i)) = target K n
    rw [← sum_subtype S (fun _ => Iff.rfl) (fun i => w i • term (L i))]
    exact (sum_filter_of_ne (fun i _ hi => hi)).trans ht
  · intro i
    have h : w i • term (L i) ≠ 0 := (mem_filter.mp i.prop).2
    exact ⟨fun e => h (by rw [e,zero_smul]),(nonzeroProduct _).mp
      (fun e => h (by rw [e,smul_zero]))⟩

theorem as_polynomials (ht : TrueTable w L) :
    (∑ i, w i • weightedTerm (L i)) = (target K n).val := by
  change (∑ i, w i • term (L i)) = target K n at ht
  rw [← Subtype.coe_inj,Submodule.coe_sum] at ht
  simpa only [Submodule.coe_smul_of_tower,weightedTerm] using ht

theorem numerical (hn : Passage.start.{u} ≤ n) :
    HeightMargins n ∧ 5 ≤ primary n ∧ 3 ≤ n :=
  ⟨margins (Passage.tall hn).entropy,((Passage.tall hn).window.last true).2.1,
    (Passage.tall hn).window.n3⟩

end Paper1.Direct
