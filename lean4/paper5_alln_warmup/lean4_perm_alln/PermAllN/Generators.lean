module
public import PermAllN.Nullity

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

/-- The stated generators, not an assumption about the entire apolar ideal. -/
def quadSpace (K : Type*) [Field K] (n : ℕ) : Submodule K (Op K n 2) :=
  Submodule.span K (axisSq K n ∪ rectDiff K n)

theorem Valid.mem [CharZero K] {A : Coeff K n} (ha : Valid A) :
    phys A ∈ quadSpace K n := by
  let B := fun p : Cell n × Cell n => A p.1 p.2 • cellPair K p.1 p.2
  let τ := fun p : Cell n × Cell n => ((p.1.1,p.2.2),(p.2.1,p.1.2))
  have ht : Function.Involutive τ := fun _ => rfl
  have axis (e f : Cell n) (h : e.1 = f.1 ∨ e.2 = f.2) : B (e,f) ∈ quadSpace K n :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨e,f,h,rfl⟩))
  have hp (p) : B p + B (τ p) ∈ quadSpace K n := by
    rcases p with ⟨e,f⟩
    by_cases h : e.1 = f.1 ∨ e.2 = f.2
    · exact Submodule.add_mem _ (axis _ _ h) (axis _ _ (h.imp_right Eq.symm))
    push Not at h
    have hm : cellPair K e f - cellPair K (e.1,f.2) (f.1,e.2) ∈ quadSpace K n :=
      Submodule.subset_span (Or.inr ⟨e.1,f.1,e.2,f.2,h.1,h.2,rfl⟩)
    simp only [B,τ,ha e f h.1 h.2]
    convert Submodule.smul_mem (quadSpace K n) (A e f) hm using 1
    apply Subtype.ext
    simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,Submodule.coe_neg,neg_smul,
      smul_add,smul_neg,sub_eq_add_neg]
  have hs : ∑ p, (B p + B (τ p)) ∈ quadSpace K n :=
    Submodule.sum_mem _ fun p _ => hp p
  have he : ∑ p, B (τ p) = ∑ p, B p := Equiv.sum_comp ht.toPerm B
  have hb : ∑ p, B p = phys A := Fintype.sum_prod_type B
  rw [sum_add_distrib,he,hb,← two_smul K] at hs
  have := Submodule.smul_mem (quadSpace K n) (2:K)⁻¹ hs
  rwa [inv_smul_smul₀ (two_ne_zero : (2:K) ≠ 0)] at this

/-- Appendix D.1 with the generator and parity certificates on the same witness. -/
theorem common_certificate [CharZero K] [Fintype I] (L : I → Parent K n)
    (hl : ∀ a i, L a i ≠ 0) :
    ∃ q ∈ quadSpace K n, act q.val (target K n).val = 0 ∧
      ∀ a, (∀ k, rk (stepMap (slotMap (L a) q.val) k) =
        min (n.choose k) (n.choose (k+2))) ∧
      ∀ e, (∑ i ∈ Finset.range (n+2),
        finrank K (ker (stepMap (slotMap (L a) q.val) (e+2*i)))) = peak n e := by
  obtain ⟨A,hA,hg⟩ := common_on L hl univ
  refine ⟨phys A,hA.mem,hA.ann,fun a => ⟨?_,parity_nullity (hg a (mem_univ a))
    (slotMap_support (L a) (phys A))⟩⟩
  intro k
  have he := (stepMap (slotMap (L a) (phys A).val) k).finrank_range_add_finrank_ker
  rw [layer_finrank, (layer_nullity (hg a (mem_univ a)) (slotMap_support (L a) (phys A)) k).1] at he
  unfold rk
  omega

end PermAllN
