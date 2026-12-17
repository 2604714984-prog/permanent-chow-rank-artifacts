module

public import PermExit1.F4Exclude
public import PermExit1.F4_T
public import PermExit1.F4Exhaust

set_option maxHeartbeats 540000
@[expose] public section
noncomputable section
namespace PermExit1.F4_W.W
open Finset Module LinearMap PermExit1.F4_0
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable [Fintype ι] [CharZero K] {w : ι → K} {L : ι → Parent K n} {n3 : 3 ≤ n}
  {D H B : Finset ι}

theorem oddBlocks (f3 : DoubleShadow n) (full : Full L n3 D) (_odd : n % 4 = 2)
    (sp : Span L n3 D) (first : First L n3 D 1 (by omega))
    (two : Pspace K n 2 (by omega) ≤ Z L D 2 (by omega)) :
    kRank L (by omega) D 3 n3 = n * n.choose 3 ∧
    ∃ E ⊆ D, E.card = n ∧ BasisBlocks L n3 E ∧
      IP K n 3 n3 ⊓ IF L E 3 n3 = IP K n 3 n3 ⊓ IF L D 3 n3 ∧
      Connected L (by omega) E D ∧ Same L n3 D := by
  obtain ⟨hk,E,sub,hc,bb,_,eq,_,edges⟩ := F4_T.T.oneSource f3 full first sp
  have conn := no_split full bb sub two
  exact ⟨hk,E,sub,hc,bb,eq,conn,propagate conn edges⟩

theorem axis (nz : ∀ i t, L i t ≠ 0) (full : Full L n3 D) (sp : Span L n3 D)
    (same : Same L n3 D) (_two : Pspace K n 2 (by omega) ≤ Z L D 2 (by omega))
    (eq : Z L univ 2 (by omega) = Z L D 2 (by omega))
    (all : ∀ i, i ∈ D ↔ FullAt (L i) (by omega)) :
    (∃ o, ∀ i ∈ D, ColumnSlots o (L i)) ∧ D = univ := by
  have hn : 2 ≤ n := by omega
  have term_ne (i) := (nonzeroProduct (L i)).mpr (nz i)
  have hz (i) := (nonzeroProduct (L i)).mp (term_ne i)
  have line := F4_T.T.linesD L n3 hz D full sp same
  have pass := (polar_eq L D 2 hn univ).mp eq
  have whole := line_propagation L n3 hz D univ line (by
    intro Q h
    rw [← mem_IF L univ 2 hn,pass,mem_IF];exact h)
  have hm := line_full L n3 univ hz whole
  obtain ⟨c⟩ := line
  exact ⟨⟨c.o,fun i hi => ⟨_,(line_columns c ⟨i,hi⟩).1⟩⟩,
    eq_univ_iff_forall.mpr fun i => (all i).mpr (hm i (mem_univ i))⟩

theorem lines (ord : WOrder w L n3 D H B) (allD : D = univ)
    (_axis : ∃ o, ∀ i ∈ D, ColumnSlots o (L i)) (sp : Span L n3 D) (same : Same L n3 D) :
    Complete L univ := by
  refine complete_of_lines L n3 ord.len (independent ord) ?_
  rw [← allD]
  exact F4_T.T.linesD L n3 (fun i => (nonzeroProduct _).mp (ord.nz i).2) D
    (fun i hi => (ord.all i).mp hi) sp same

theorem weights (ord : WOrder w L n3 D H B) (eq : D = univ) (sp : Span L n3 D)
    (same : Same L n3 D) (ax : ∃ o, ∀ i ∈ D, ColumnSlots o (L i)) (charLaw : WeightLaw K n) :
    ∃ c : LineData L univ, Function.Bijective c.s ∧ ∀ i : (univ : Finset ι),
      (G n : K) * (∏ a, (c.d a : K)) * w i * (c.ρ i : K) = ∏ a, rowSign K (c.s i) a := by
  obtain ⟨c,hc⟩ := lines ord eq ax sp same
  let e := Equiv.ofBijective c.s hc
  let v := fun s => w (e.symm s) * (c.ρ (e.symm s) : K)
  have he : ∑ s,v s • signTerm s c.d c.o = target K n := by
    rw [← Equiv.sum_comp e]
    have h (i : (univ : Finset ι)) :
        v (e i) • signTerm (e i) c.d c.o = w i • term (L i) := by
      rw [c.eq]
      simp only [v,e.symm_apply_apply,mul_smul];rfl
    simp_rw [h]
    rw [← sum_subtype univ (fun i => Iff.rfl) (fun i => w i • term (L i))]
    exact ord.ht
  refine ⟨c,hc,fun i => ?_⟩
  have hw := (charLaw n3 c.d v c.o).mp he (e i)
  unfold v at hw
  rw [e.symm_apply_apply,← mul_assoc] at hw
  exact hw

end PermExit1.F4_W.W
