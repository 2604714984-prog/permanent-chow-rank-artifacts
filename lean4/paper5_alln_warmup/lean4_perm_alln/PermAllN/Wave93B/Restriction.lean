module
public import PermAllN.Wave93B.Boards
public import PermAllN.Wave93B.BoxLeading

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

open Board MvPolynomial
variable {K I : Type*} [Field K] {j k r t : ℕ}

def matchingOp (K : Type*) [Field K] {A : Box n} (ha : OnLayer A r) : Op K n r :=
  ⟨monomial (graph ⟨A,ha.1.trans ha.2.symm⟩) 1,
    isHomogeneous_monomial _ ((degree_graph _).trans ha.1)⟩

def apart (A B : Box n) := Disjoint A.1 B.1 ∧ Disjoint A.2 B.2

theorem axis_add {S T : Face n} (h : Disjoint S T) (i : Fin n) :
    (if i ∈ S then 1 else 0) + (if i ∈ T then 1 else 0) =
      (if i ∈ S ∪ T then 1 else 0) := by
  rw [disjoint_left] at h
  simp only [mem_union]
  split_ifs <;> grind

theorem combine [CharZero K] (D : Op K n j) {A B : Box n} (ha : OnLayer A r)
    (hb : OnLayer B t) (hd : apart A B) (he : t+r=k) :
    coord K n (j+r) t (mulOp D (matchingOp K ha)) B =
      coord K n j k D (B.1 ∪ A.1,B.2 ∪ A.2) := by
  have hu : OnLayer (B.1 ∪ A.1,B.2 ∪ A.2) k := by
    simp only [OnLayer,card_union_of_disjoint hd.1.symm,card_union_of_disjoint hd.2.symm,
      ha.1,ha.2,hb.1,hb.2,he,and_self]
  rw [chart_at hb,chart_at hu,mulOp_val,← act_mul,mul_comm D.val] 
  simp only [matchingOp]
  rw [← mul_assoc,monomial_mul_monomial,one_mul,mul_comm _ D.val,act_mul]
  have hact : act (monomial (graph ⟨B,hb.1.trans hb.2.symm⟩ +
      graph ⟨A,ha.1.trans ha.2.symm⟩) 1) (target K n).val =
      act (monomial (graph ⟨(B.1 ∪ A.1,B.2 ∪ A.2),hu.1.trans hu.2.symm⟩) 1) (target K n).val := by
    apply action_eq
    · funext i;rw [rows_add,rows_graph,rows_graph,rows_graph];exact axis_add hd.1.symm i
    funext i;rw [cols_add,cols_graph,cols_graph,cols_graph];exact axis_add hd.2.symm i
  rw [hact,← act_mul,mul_comm,act_mul]

theorem separate [CharZero K] (D : Op K n j) {A B : Box n} (ha : OnLayer A r)
    (hb : OnLayer B t) (he : coord K n (j+r) t (mulOp D (matchingOp K ha)) B ≠ 0) :
    apart A B := by
  let u : Board.Data n := ⟨B,hb.1.trans hb.2.symm⟩
  let v : Board.Data n := ⟨A,ha.1.trans ha.2.symm⟩
  have hg : Board.Good (graph u + graph v) := by
    by_contra hh
    apply he
    rw [chart_at hb,mulOp_val,← act_mul,mul_comm D.val,← mul_assoc]
    simp only [matchingOp]
    rw [monomial_mul_monomial,one_mul,mul_comm,act_mul,action_zero hh,map_zero,map_zero]
  constructor
  · apply disjoint_left.mpr
    intro i hx hy
    have := hg.1 i
    simp [rows_graph,u,v,hx,hy] at this
  apply disjoint_left.mpr
  intro i hx hy
  have := hg.2 i
  simp [cols_graph,u,v,hx,hy] at this

theorem survives {L : I → Parent K n} {P : Finset I} {D : Op K n j}
    (hd : D ∈ vanishAt L P j) (E : Op K n r) : mulOp D E ∈ vanishAt L P (j+r) := by
  apply vanish_iff.mpr
  intro i hi
  apply embedLayer_injective
  rw [embed_joint,mulOp_val,slotMap_mul,← embed_joint L D i,vanish_iff.mp hd i hi,map_zero,map_zero,map_zero];rfl

theorem restrict_lead [CharZero K] {D : Op K n j} {A B : Box n} (ha : OnLayer A r)
    (hb : OnLayer B t) (hd : apart A B) (he : t+r=k)
    (hl : BoxLead (coord K n j k D) (B.1 ∪ A.1,B.2 ∪ A.2)) :
    BoxLead (coord K n (j+r) t (mulOp D (matchingOp K ha))) B := by
  refine ⟨by rw [combine D ha hb hd he];exact hl.1,?_⟩
  intro C hc
  have h := coord_layer hc
  have h' := separate D ha h hc
  rw [combine D ha h h' he] at hc
  have e := hl.2 _ hc
  have eq (X Y : Box n) (hx : apart Y X) :
      heightB (X.1 ∪ Y.1,X.2 ∪ Y.2) = heightB X + heightB Y := by
    simp only [heightB,wt,sum_union hx.1.symm,sum_union hx.2.symm]
    ring
  rw [eq _ _ hd,eq _ _ h'] at e
  omega

variable {L : I → Parent K n} {P : Finset I}
theorem board_sizes (u) (hu : u ∈ cornersB (chartSpace L P j k)) :
    u.1.card=k ∧ u.2.card=k := by
  obtain ⟨_,⟨D,_,rfl⟩,he⟩ := (mem_cornersB _ _).mp hu
  exact coord_layer he.1

theorem descend [CharZero K] (ht : t ≤ k) :
    SubBoards (cornersB (chartSpace L P j k)) t ⊆ cornersB (chartSpace L P (j+(k-t)) t) := by
  intro B hb
  obtain ⟨hb,U,hu,hs,ht'⟩ := mem_filter.mp hb
  have eb : OnLayer B t :=
    ⟨(mem_powersetCard.mp (mem_product.mp hb).1).2,(mem_powersetCard.mp (mem_product.mp hb).2).2⟩
  have eu := board_sizes U hu
  obtain ⟨_,⟨D,hd,rfl⟩,hD⟩ := (mem_cornersB _ _).mp hu
  let A := (U.1 \ B.1,U.2 \ B.2)
  have ea : OnLayer A (k-t) := by
    simp [OnLayer,A,card_sdiff_of_subset hs,card_sdiff_of_subset ht',eu,eb.1,eb.2]
  have ha : apart A B := ⟨disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2,
    disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2⟩
  refine (mem_cornersB _ _).mpr ⟨_,⟨_,survives hd (matchingOp K ea),rfl⟩,
    restrict_lead ea eb ha (Nat.add_sub_of_le ht) ?_⟩
  simpa only [A,union_sdiff_of_subset hs,union_sdiff_of_subset ht'] using hD

theorem descend_card [CharZero K] [Fintype I] {w : I → K} (h : TrueTable w L)
    (P : Finset I) (hj : j+k=n) (ht : t ≤ k) :
    (SubBoards (cornersB (chartSpace L P j k)) t).card ≤ residual L P (n-t) := by
  have e := card_le_card (descend (j := j) (L := L) (P := P) ht)
  rwa [cornersB_card,chart_dim h _ (by omega),show j+(k-t)=n-t by omega] at e

end PermAllN.Wave93B

