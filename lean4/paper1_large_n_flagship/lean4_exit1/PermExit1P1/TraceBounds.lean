module
public import PermExit1P1.UniformPrice

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j n : ℕ} {c l w m : ℝ}

theorem orthoRange {P : LayerOp N j} (hp : Projector P) : ortho P.mulVecLin.range = P := by
  obtain ⟨hQ,hR⟩ := orthoSpec P.mulVecLin.range
  have h1 := leftFix hp.2 hR.le
  have h2 := leftFix hQ.2 hR.ge
  exact (rightFix hp hQ h1).symm.trans h2

theorem traceWindowReal (S : SpectralData N D j c) (hw : 0 < w) (hm : 0 < m)
    (hn : windowStart D w m ≤ n) (hN : (n:ℝ)/2 ≤ N) (hN' : N ≤ 2*n)
    (hj : |(j:ℝ)-N/2| ≤ w*(n:ℝ)^(3/4:ℝ)) (hl : 4 < l)
    (hlog : log n ≤ l) (hu : l ≤ m*√n*log n) (P : LayerOp N j) (hp : Projector P) :
    let C := combinedCost D c (uniformPrice D c)
    ‖normalized (P*S.residual)‖ ≤ relativeError N j l C (densityOf P.mulVecLin.range) (meanMix P) ∧
    ‖normalized S.residual‖ ≤ C*(l/N)^2 := by
  have hs : boundaryIndex D w ≤ n := (max_le_iff.mp hn).1
  obtain ⟨h0,lo,hi⟩ := centralBand hw hs hN hj
  have hb := S.uniformAnalyticCost h0 lo hi hN' hl hlog (windowOrder hm hn hN hu)
  have h := windowTransfer S hw hs hN hN' hj hl hlog S.actualG S.flipG hb
    ⊤ P.mulVecLin.range le_top
  dsimp only at h
  rw [orthoRange hp] at h
  exact ⟨h.2.1,h.2.2.1⟩

def MomentWindow (n N j D l : ℕ) (Cwin Cmom : ℝ) : Prop :=
  (n:ℝ)/2 ≤ N ∧ N ≤ 2*n ∧ j+D ≤ N ∧
  |(j:ℝ)-N/2| ≤ Cwin*(n:ℝ)^(3/4:ℝ) ∧ 4 < l ∧
    log n ≤ (l:ℝ) ∧ (l:ℝ) ≤ Cmom*√n*log n

theorem traceBounds (D : ℕ) (hd : 1 ≤ D) (c_Q Cwin Cmom : ℝ)
    (pos : 0 < c_Q ∧ 0 < Cwin ∧ 0 < Cmom) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ N j l : ℕ,
      (n:ℝ)/2 ≤ N ∧ N ≤ 2*n ∧ j+D ≤ N ∧
      |(j:ℝ)-N/2| ≤ Cwin*(n:ℝ)^(3/4:ℝ) ∧ 4 < l ∧
      log n ≤ (l:ℝ) ∧ (l:ℝ) ≤ Cmom*√n*log n →
      ∀ (S : SpectralData N D j c_Q) (P : LayerOp N j), Projector P →
        ‖normalized (P*S.residual)‖ ≤
          relativeError N j l C (densityOf P.mulVecLin.range) (meanMix P) ∧
        ‖normalized S.residual‖ ≤ C*((l:ℝ)/N)^2 := by
  refine ⟨combinedCost D c_Q (uniformPrice D c_Q),combinedPositive D pos.1,
    windowStart D Cwin Cmom,?_,?_⟩
  · exact hd.trans ((show D ≤ boundaryIndex D Cwin by unfold boundaryIndex;omega).trans
      (le_max_left ..))
  intro n hn N j l h S P hp
  obtain ⟨hN,hN',_,hj,hl,hlog,hu⟩ := h
  exact traceWindowReal S pos.2.1 pos.2.2 hn hN hN' hj (by exact_mod_cast hl) hlog hu P hp

def chosenPair (D : ℕ) (hd : 1 ≤ D) (c_Q Cwin Cmom : ℝ)
    (pos : 0 < c_Q ∧ 0 < Cwin ∧ 0 < Cmom) : ℝ × ℕ :=
  let h := traceBounds D hd c_Q Cwin Cmom pos
  (h.choose,h.choose_spec.2.choose)

theorem chosenPairPos (D : ℕ) (hd : 1 ≤ D) (c_Q Cwin Cmom : ℝ)
    (pos : 0 < c_Q ∧ 0 < Cwin ∧ 0 < Cmom) :
    let w := chosenPair D hd c_Q Cwin Cmom pos
    0 < w.1 ∧ 1 ≤ w.2 := by
  have h := (traceBounds D hd c_Q Cwin Cmom pos).choose_spec
  exact ⟨h.1,h.2.choose_spec.1⟩

theorem part1_4 (D : ℕ) (hd : 1 ≤ D) (c_Q Cwin Cmom : ℝ)
    (pos : 0 < c_Q ∧ 0 < Cwin ∧ 0 < Cmom) :
    let w := chosenPair D hd c_Q Cwin Cmom pos
    ∀ n ≥ w.2, ∀ N j l : ℕ, (n:ℝ)/2 ≤ N → N ≤ 2*n → j+D ≤ N →
      MomentWindow n N j D l Cwin Cmom →
      ∀ (S : SpectralData N D j c_Q) (W : Space N D) (V : Space N j), S.Q.mulVecLin.range ≤ W →
        let P := ortho V
        let E := relativeError N j l w.1
        let v := densityOf V
        let τ := meanMix P
        ‖normalized (P*S.residual)‖ ≤ E v τ ∧
        v - E v τ ≤ densityOf (productSpace W V) ∧
        meanMix (1-P) = τ ∧
        v - E (1-v) τ - w.1*((l:ℝ)/N)^2 ≤ densityOf (productSpace W V) := by
  intro w n hn N j l hN hN' hj hm S W V hw P E v τ
  have hb := (traceBounds D hd c_Q Cwin Cmom pos).choose_spec.2.choose_spec.2
    n hn N j l ⟨hN,hN',hj,hm.2.2.2⟩ S
  obtain ⟨hp,hV⟩ := orthoSpec V
  change Projector P at hp
  change P.mulVecLin.range = V at hV
  obtain ⟨hdens,ht,hv⟩ := S.densityBounds hw P hp.1 hp.2
  have h1 := (hb P hp).1
  have h2 := (hb (1-P) hp.compl).1
  have h3 := (hb P hp).2
  rw [hV] at h1 hdens hv
  rw [ht,hv,S.residualReal hp.compl] at h2
  rw [S.fullTraceLoss,norm_neg,Complex.norm_real,Real.norm_eq_abs] at h3
  refine ⟨h1,?_,ht,?_⟩
  · rw [S.residualReal hp] at h1
    exact (sub_le_sub_left ((min_le_left _ _).trans h1) _).trans hdens
  rw [sub_sub]
  exact (sub_le_sub_left ((min_le_right _ _).trans (add_le_add h2
    ((le_abs_self _).trans h3))) _).trans hdens

end Perm86.P1
