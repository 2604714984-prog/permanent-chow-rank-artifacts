module
public import PermAllN.Wave93B.Words

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Sparse
set_option maxHeartbeats 1200000
open MvPolynomial Board
open scoped Pointwise
variable {K I : Type*} [Field K] {j : ℕ}

open Clifford
variable {L : I → Parent K n} {P : Finset I}

def flat (K : Type*) [Field K] (P : Finset I) (n j : ℕ) :
    Ambient K P n j →ₗ[K] (P × PermExit1.Sub (Fin n) j → K) where
  toFun x p := x p.1 p.2
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def tags (L : I → Parent K n) (P : Finset I) (j : ℕ) :=
  flagsK (((W L j).map (project P)).map (flat K P n j))

theorem witness (D : Op K n j) (h : D ∉ vanishAt L P j) :
    ∃ p ∈ tags L P j, slotMap (L p.1) D.val p.2.val ≠ 0 := by
  classical
  let x := flat K P n j (project (K:=K) P (joint L j D))
  have hx : x ≠ 0 := by
    intro he
    apply h
    apply vanish_iff.mpr
    intro i hi
    funext S
    exact congrFun he (⟨i,hi⟩,S)
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hx
  obtain ⟨t,ht,hmax⟩ := exists_max_image (univ.filter (fun i => x i ≠ 0)) labelK
    ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  have hm := (mem_filter.mp ht).2
  exact ⟨t,(mem_flagsK _ _).mpr ⟨x,⟨_,⟨_,⟨D,rfl⟩,rfl⟩,rfl⟩,hm,
    fun i h => hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)⟩,hm⟩

def allTags (L : I → Parent K n) (P : Finset I) (j : ℕ) : Finset (Idx n) :=
  (tags L P j).biUnion fun p => (subprod (L p.1) p.2.val).val.support

theorem tags_bound (h : ∀ i ∈ P, TwoCells (L i)) (j : ℕ) :
    (allTags L P j).card ≤ 2^j * a L P j := by
  have he : (tags L P j).card ≤ a L P j := by
    rw [tags,flagsK_card]
    exact Submodule.finrank_map_le _ _
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_left (2^j) he)
  rw [mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p _
  simpa only [p.2.property] using product_bound (h _ p.1.property) p.2.val

abbrev dataAt {B : Box n} (h : OnLayer B j) : Board.Data n := ⟨B,h.1.trans h.2.symm⟩

def opWord {B : Box n} (K : Type*) [Field K] (h : OnLayer B j)
    (p : Equiv.Perm B.1) : Op K n j :=
  ⟨monomial (word (dataAt h) p) 1,isHomogeneous_monomial _ (by
    simp [word,Finsupp.degree_single]
    exact h.1)⟩

theorem word_detect [CharZero K] {B : Box n} (h : OnLayer B j)
    (p : Equiv.Perm B.1) (_hj : j≤n) :
    BoxLead (coord K n j (n-j) (opWord K h p)) (opp B) := by
  have hh : OnLayer (opp B) (n-j) := by simp [OnLayer,opp,card_compl,h.1,h.2]
  have e : act (opWord K h p).val (target K n).val =
      act (monomial (graph (dataAt h)) 1) (target K n).val := by
    apply action_eq
    · funext i;rw [word_rows,rows_graph]
    funext i;rw [word_cols,cols_graph]
  have ev (T : Box n) (ht : OnLayer T (n-j)) :
      coord K n j (n-j) (opWord K h p) T =
        if opp T=B then 1 else 0 := by
    change chart K n (n-j) (act (opWord K h p).val (target K n).val) T = _
    rw [e]
    simp only [chart,pi_apply,dite_eq_left ht,test_graph]
    split_ifs <;> first | rfl | (exfalso;apply ‹¬_›;apply Subtype.ext;assumption) |
      (exfalso;apply ‹¬_›;exact congrArg Subtype.val ‹opposite _ = _›)
  refine ⟨by rw [ev _ hh,opp_inv,ite_eq_left rfl];exact one_ne_zero,?_⟩
  intro T hT
  rw [ev T (coord_layer hT)] at hT
  have ht : opp T=B := Classical.byContradiction fun he => hT (ite_eq_right he)
  rw [← ht,opp_inv]

theorem tag_cover [CharZero K] (hj : j≤n) {B : Box n} (hb : B ∈ retained L P j) :
    words (dataAt (j:=j) (B:=B) (retained_sizes P _ hb)) ⊆ allTags L P j := by
  intro α hα
  obtain ⟨p,_,rfl⟩ := mem_image.mp hα
  have h : OnLayer B j := retained_sizes P _ hb
  have hv : opWord K h p ∉ vanishAt L P j := by
    intro hm
    apply (mem_sdiff.mp hb).2
    exact mem_image.mpr ⟨opp B,(mem_cornersB _ _).mpr
      ⟨_,⟨_,hm,rfl⟩,word_detect h p hj⟩,opp_inv B⟩
  obtain ⟨u,hu,he⟩ := witness _ hv
  rw [slotMap_apply] at he
  change constantCoeff (act (monomial _ 1) _) ≠ 0 at he
  rw [act_diag] at he
  exact mem_biUnion.mpr ⟨u,hu,mem_support_iff.mpr (right_ne_zero_of_mul he)⟩

theorem subprod_cap [Fintype I] [CharZero K] {w : I → K} (h : TrueTable w L)
    (sp : ∀ i ∈ P, TwoCells (L i)) (hj : j≤n) :
    j.factorial * kept L P j ≤ 2^j * a L P j := by
  classical
  let tag := fun b : retained L P j => dataAt (j:=j) (B:=b.val) (retained_sizes P _ b.property)
  let F := fun b => words (tag b)
  have hd : (↑(univ : Finset (retained L P j)) : Set (retained L P j)).PairwiseDisjoint F := by
    intro s _ t _ hne
    exact disjoint_words fun he => hne (Subtype.ext (congrArg (fun u : Board.Data n => u.val) he))
  have e : univ.biUnion F ⊆ allTags L P j := by
    intro α hα
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hα
    exact tag_cover hj b.property hb
  have hh := (card_le_card e).trans (tags_bound sp j)
  have hf (b : retained L P j) : (F b).card = j.factorial := by
    rw [show F b=words (tag b) from rfl,words_count]
    exact congrArg Nat.factorial (retained_sizes P _ b.property).1
  rw [card_biUnion hd] at hh
  simpa only [hf,sum_const,card_univ,Fintype.card_coe,retained_card h P hj,smul_eq_mul,
    mul_comm (kept L P j)] using hh

end Sparse

end PermAllN.Wave93B
