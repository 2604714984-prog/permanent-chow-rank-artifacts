import PHigh
import PermExit1.F3Derived

/-! Scalar extension on the full input, with the early kernel and
the same projected error space for every high parent. -/
noncomputable section
namespace Paper1.Extension
open PermExit1 PermExit1.F3 Module LinearMap Finset
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1800
universe u v
variable {K : Type u} [Field K] [CharZero K] {n p : ℕ} {ι : Type v} [Fintype ι]
    {L : ι → Parent K n} {n2 : 2 ≤ n} {a : EvalFamily L n2}
    {he : 1 ≤ p+2 ∧ p+2 < n}

def OnFullInput (B : HighData L n2 p (p+2) rfl he a) : Prop :=
  (∀ (x : ker B.E) (Q : J_phys K n n2),
    tuple a (p+2) (by omega) (B.actPack.μ₂ Q x.val.val) ∈ B.err) ∧
  ∀ (i : B.high) (U : Submodule K (Phi (L i) p (by omega))) (f : Op K n 1),
    (∀ u ∈ U, ∀ Q : J_phys K n n2, markedWord (L i) n2 (p+2) (by omega) f
      (quadPhi (L i) n2 p (by omega) Q u) = 0) →
    ∀ u ∈ U, eligible B (B.Hlift (insertAt L B.high p (by omega) i u)).val f

omit [Fintype ι] in
theorem extension_all (B : HighData L n2 p (p+2) rfl he a) : OnFullInput B := by
  refine ⟨?_,?_⟩
  · intro x Q
    refine ⟨_,⟨⟨?_,?_⟩,?_⟩,rfl⟩
    · apply (mem_readings_ker _ _ _ _ _).mpr
      intro i hi
      change read (L i) (p+2) _ (a.e i _ (B.actPack.μ₂ Q x.val.val)) = 0
      rw [(B.actPack.two Q _).1 i]
      exact read_mul_zero p _ _ _ _ _ ((mem_readings_ker _ _ _ _ _).mp x.val.property i hi)
    · apply mem_ker.mpr
      apply Subtype.ext
      change act (a.π _ (B.actPack.μ₂ Q x.val.val)).val (target K n).val = 0
      rw [(B.actPack.two Q _).2, mulOp_val, act_mul, (mem_Ann _ n2 _).mp Q.property, map_zero]
    · suffices h : B.actPack.μ₂ Q x.val.val ∈ ker (readings a B.high (p+2) (by omega)) by
        exact show readings a B.high (p+2) _ _ ∈ B.loss by rw [mem_ker.mp h]; exact B.loss.zero_mem
      apply (mem_readings_ker _ _ _ _ _).mpr
      intro i hi
      change read (L i) (p+2) _ (a.e i _ (B.actPack.μ₂ Q x.val.val)) = 0
      rw [(B.actPack.two Q _).1 i]
      have hx : x.val.val ∈ ker (readings a B.high p (by omega)) := x.property
      exact read_mul_zero p _ _ _ _ _ ((mem_readings_ker _ _ _ _ _).mp hx i hi)
  · intro i U f kills u hu Q
    obtain ⟨A⟩ := extend B i
    obtain ⟨ψ,hψ⟩ := markDescend B i A
    have h := (hψ f).2 Q u
    rw [kills u hu Q,map_zero] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp h.symm

open Perm86.Merge
variable [DecidableEq ι]

theorem scalar_extension {w : ι → K} (ht : TrueTable w L)
    (he : 1 ≤ p+2 ∧ p+2 < n) (ord : PermExit1P3C.IndexOrder ι)
    (split : PermExit1P3C.ActualPartition K n ι L n2
      (PermExit1P3C.ordinary K n ι L n2) ord p (by omega))
    (ordered : ∀ i ∈ split.high, ∀ j ∈ split.low, ord.enum.symm i < ord.enum.symm j) :
    let A := PermExit1P3C.ordinary K n ι L n2
    let θ := ∑ i ∈ split.H, min (PermExit1P3C.vInc A (ord.beforeEl i) i p (by omega))
      (n.choose p - PermExit1P3C.vInc A (ord.beforeEl i) i p (by omega))
    let q := PermExit1P3C.kRank A univ (p+2) (by omega) -
      PermExit1P3C.kRank A (split.D1 ∪ split.H) (p+2) (by omega)
    ∃ B : PermExit1P3C.HighData K n ι L n2 (slots L n2) p (p+2) rfl he A,
      B.order = ord ∧ B.split.D1 = split.D1 ∧ B.split.H = split.H ∧
      B.split.high = split.high ∧ B.split.low = split.low ∧
      (∑ i ∈ split.high, PermExit1P3C.vInc A (ord.beforeEl i) i p (by omega)) =
        finrank K (LinearMap.range (PermExit1P3C.highEval (slots L n2) A
          B.split.D1 B.split.high p (by omega))) ∧
      finrank K (ker B.π) ≤ θ ∧
      finrank K (data B).err ≤ finrank K (J_phys K n n2)*θ +
        (∑ i ∈ split.low, PermExit1P3C.bInc A (ord.beforeEl i) i (p+2) (by omega)) + q ∧
      OnFullInput (data B) := by
  intro A θ q
  obtain ⟨B,ho,hd,hh,hi,lo,e,k,err⟩ :=
    PermExit1P3C.Scalar.projection ht (slots L n2) rfl he ord split ordered
  refine ⟨B,ho,hd,hh,hi,lo,e,k,?_,extension_all _⟩
  have d : PermExit1P3C.Jstar K n n2 = finrank K (J_phys K n n2) :=
    (quadEquiv K n n2).finrank_eq
  rw [d] at err
  exact (Submodule.finrank_mono (error_le B)).trans err

end Paper1.Extension
