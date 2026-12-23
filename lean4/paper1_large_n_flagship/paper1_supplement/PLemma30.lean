import PermExit1P2.CommonLex
import PermExit1P2.GNeighbor

/- Independent check of the hypotheses and the common-order conclusion
   of Lemma 30 in the 22 December revision. Uses the frozen project. -/
noncomputable section
namespace Paper1Revision
open Finset Real Perm86.P2 Perm86.P2.Lex

variable {m s : ℕ} {a w : ℝ}

theorem room_of_window (ha : 0 < a) (hb : a < 1/100)
    (hm : 128 ≤ a*m) (hs : |(s:ℝ)-m/2| ≤ a*m/32) :
    Perm86.P2.Lex.Room m s a ∧ 4 ≤ depth m a ∧
    a*m/4 ≤ (batch m a:ℝ)-1 ∧ depth m a+batch m a ≤ ⌊a*m⌋₊ := by
  have hk : 4 ≤ depth m a := by
    unfold depth
    apply (Nat.le_floor_iff (by positivity : 0 ≤ a*m/32)).mpr
    push_cast
    linarith
  have h : Perm86.P2.Lex.Room m s a := by
    refine ⟨ha,hb,by omega,?_⟩
    unfold depth
    linarith only [hs,hm,Nat.floor_le (by positivity : 0 ≤ a*m/32)]
  obtain ⟨_,_,_,h₁,h₂,_⟩ := h.numbers
  exact ⟨h,hk,h₁,h₂⟩

private theorem simultaneous {C F G B y z W : ℝ}
    (hc : 0 < C) (hw : 0 ≤ W) (h₀ : 0 ≤ F)
    (hf : F ≤ C*(z-y+W)) (hg : G = F+z-y) (hb : B ≤ F+G) :
    let U := (2*C+1)*(z-y+W)
    F ≤ U ∧ G ≤ U ∧ B ≤ U := by
  have h : 0 ≤ z-y+W := nonneg_of_mul_nonneg_right (h₀.trans hf) hc
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> linarith only [h,hf,hg,hb,h₀,hw]

theorem common_order {K : Type*} [Field K] [CharZero K]
    {X : Space K m 1} {Y : Space K m s} {Z : Space K m (s+1)}
    (ha : 0 < a) (hb : a < 1/100)
    (hm : 128 ≤ a*m) (hs : |(s:ℝ)-m/2| ≤ a*m/32)
    (avg : avgDefect X ⌊a*m⌋₊ ≤ w)
    (inc : ∀ x ∈ X, ∀ y ∈ Y, product x y ∈ Z) :
    let U := (2*(6528/a)+1)*(density Z-density Y+224/(a^2*m)*w)
    ∃ r : Initial.History m, r.Nodup ∧ r.toFinset = univ ∧
      let f := mark r Y
      let g := mark r Z
      Swap.forward m s f g ≤ U ∧ Swap.backward m s f g ≤ U ∧
      Swap.beta m s f ≤ U ∧ density Y * log (1/density Y) ≤ 2*m*Swap.beta m s f := by
  obtain ⟨L,hL⟩ := represent X
  have hw : 0 ≤ w := (Initial.totalPos L ∅ _).trans ((hL.total _).le.trans avg)
  have room := (room_of_window ha hb hm hs).1
  obtain ⟨_,_,hw',r,nodup,full,hf,hg,hsw,hent,_⟩ :=
    commonLex15 (Ground.neighbor X s) inc room hw avg
  have h₀ : 0 ≤ Swap.forward m s (mark r Y) (mark r Z) := by
    unfold Swap.forward Swap.boundary Swap.edges
    refine div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_) (by positivity)
    split
    · exact le_max_right _ _
    · exact le_rfl
  obtain ⟨u,v,t⟩ := simultaneous (by positivity) hw' h₀ hf hg hsw
  exact ⟨r,nodup,full,u,v,t,hent⟩

#print axioms room_of_window
#print axioms common_order
end Paper1Revision
