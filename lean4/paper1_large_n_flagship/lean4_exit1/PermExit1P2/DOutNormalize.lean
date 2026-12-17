module

public import PermExit1P2.DOutCount

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical

universe u
variable {K : Type u} [Field K] {n s : ℕ} {L : Parent K n} {src : P2NumericInterface}

open Quad

variable {m d h x : ℕ} {z : EndPlan src}

variable {H F : Flags n} {v : Cursor K n s}

theorem supportPart {V : Space K n d} (p : Supported v.R v.hits V) (H F : Flags n) :
    Supported (v.R ∪ H) (v.hits ∪ F) (part H V (number F)) := by
  intro y hy S e
  have h : S.val ∩ H = F := numberInj (support H V _ y hy S e)
  obtain ⟨y,hy,rfl⟩ := hy
  have k : y S ≠ 0 := by
    intro d
    simp [mask,d] at e
  rw [inter_union_distrib_left,p _ hy.1 _ k,h]

theorem pinCard (hs : H ⊆ v.Rᶜ) (hf : F ⊆ H) :
    n-(v.R ∪ H).card = v.m-H.card ∧
      (v.hits ∪ F).card = v.hits.card+F.card := by
  have h : Disjoint v.R H := disjoint_left.mpr fun _ a b => mem_compl.mp (hs b) a
  rw [card_union_of_disjoint h,card_union_of_disjoint ((h.mono_left v.subset).mono_right hf)]
  unfold Cursor.m
  omega

def inD (v : Cursor K n s) (H F : Flags n) :=
  dim (part H (v.pieces 0) (number F))/Nat.choose (v.m-H.card) (v.occupation-F.card)

def outD (v : Cursor K n s) (H F : Flags n) (Z : Space K n (s+2)) :=
  dim (part H Z (number F))/Nat.choose (v.m-H.card) (v.occupation-F.card+2)

theorem inBand (p : Supported v.R v.hits (v.pieces 0))
    (hs : H ⊆ v.Rᶜ) (hf : F ⊆ H) (hi : H.card+v.occupation ≤ v.m) :
    inD v H F ∈ Set.Icc (0:ℝ) 1 := by
  have q := Lex.supportCap (supportPart p H F)
  rw [(pinCard hs hf).1,(pinCard hs hf).2] at q
  have h : (Nat.choose (v.m-H.card) (v.occupation-F.card):ℝ) > 0 := by
    exact_mod_cast Nat.choose_pos (by omega)
  exact ⟨by unfold inD dim;positivity,(div_le_one h).mpr (by
    rw [show s+0-(v.hits.card+F.card) = v.occupation-F.card by unfold Cursor.occupation;omega] at q
    exact q)⟩

theorem partWeighted (H : Flags n) (V : Space K n d) (w : ℕ → ℝ) :
    ∑ k ∈ range (timeEnd n), weight H V (m.choose x) k*w k =
      ∑ F ∈ H.powerset, dim (part H V (number F))/m.choose x*w (number F) := by
  simpa only [weight,div_eq_mul_inv,mul_assoc] using
    dPattern (V:=V) H (fun k => ((m.choose x:ℝ)⁻¹)*w k)

theorem bottomNorm (v : Cursor K n s) (H : Flags n) (hi : H.card+v.occupation ≤ v.m) :
    (∑ F ∈ H.powerset, pWeight v.m v.occupation H.card F.card * inD v H F) = bottom v := by
  have q := partWeighted (m:=v.m) (x:=v.occupation) H (v.pieces 0) (fun _ => 1)
  simp only [mul_one,sumWeight] at q
  refine Eq.trans (sum_congr rfl ?_) q.symm
  intro F _
  have h : 0 < (Nat.choose (v.m-H.card) (v.occupation-F.card):ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  unfold pWeight inD
  rw [div_mul_div_comm,mul_comm (↑(_ : ℕ):ℝ) (dim _), mul_div_mul_right _ _ h.ne']

theorem adjustedNorm (v : Cursor K n s) (H : Flags n) (lo : H.card+2 ≤ v.occupation)
    (hi : H.card+2+v.occupation ≤ v.m) :
    (∑ F ∈ H.powerset, pWeight v.m (v.occupation+2) H.card F.card * inD v H F) =
      adjusted v H := by
  unfold adjusted
  rw [partWeighted]
  apply sum_congr rfl
  intro F hF
  have f := mem_powerset.mp hF
  have h : 0 < (Nat.choose (v.m-H.card) (v.occupation-F.card):ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [counted f,pRatio lo hi (card_le_card f),mul_right_comm]
  unfold pWeight inD
  rw [div_mul_div_comm,mul_comm (↑(_ : ℕ):ℝ) (dim _),mul_div_mul_right _ _ h.ne']

theorem outputNorm (v : Cursor K n s) (H : Flags n) (Z : Space K n (s+2))
    (lo : H.card+2 ≤ v.occupation) (hi : H.card+2+v.occupation ≤ v.m) :
    (∑ F ∈ H.powerset, pWeight v.m (v.occupation+2) H.card F.card * outD v H F Z) =
      outLevel v Z := by
  have q := partWeighted (m:=v.m) (x:=v.occupation+2) H Z (fun _ => 1)
  simp only [mul_one,sumWeight] at q
  refine Eq.trans (sum_congr rfl ?_) q.symm
  intro F hF
  have f := card_le_card (mem_powerset.mp hF)
  have h : 0 < (Nat.choose (v.m-H.card) (v.occupation-F.card+2):ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  unfold pWeight outD
  rw [show v.occupation+2-F.card=v.occupation-F.card+2 by omega,div_mul_div_comm,
    mul_comm (↑(_ : ℕ):ℝ) (dim _),mul_div_mul_right _ _ h.ne']
