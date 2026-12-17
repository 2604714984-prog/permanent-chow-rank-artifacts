module
public import PermAllN.Wave93B.Odd

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

variable {P : Parent K n} {O : Submodule K (V K n)}

def pairClosed (P : Parent K n) (O : Submodule K (V K n)) :=
  ∀ g f, ∀ q ∈ imageY P, (cell P g ⋄ cell P f) ⋄ q ∈ O

def quad (P : Parent K n) (a b c d : Cell n) :=
  (cell P a ⋄ cell P b) ⋄ (cell P c ⋄ cell P d)

theorem rotate (a b c d : Cell n) :
    quad P a b c d = quad P a c b d := by
  unfold quad
  rw [← sqMul_assoc,← sqMul_assoc,sqMul_assoc _ (cell P b) (cell P c),
    sqMul_comm (cell P b) (cell P c),← sqMul_assoc]

variable [CharZero K]

theorem clash (hc : pairClosed P O) {a b c d : Cell n}
    (h : a.1=b.1 ∨ a.1=c.1 ∨ a.1=d.1 ∨ a.2=b.2 ∨ a.2=c.2 ∨ a.2=d.2) :
    (cell P b ⋄ (cell P c ⋄ cell P d)) ⋄ cell P a ∈ O := by
  have aux (x y z : Cell n) (hh : a.1=x.1 ∨ a.2=x.2) : quad P a x y z ∈ O := by
    unfold quad;rw [sqMul_comm]
    exact hc y z _ (same P a x hh)
  rw [sqMul_comm,← sqMul_assoc]
  change quad P a b c d ∈ O
  rcases (show (a.1=b.1 ∨ a.2=b.2) ∨ (a.1=c.1 ∨ a.2=c.2) ∨ (a.1=d.1 ∨ a.2=d.2) by tauto)
    with h|h|h
  · exact aux b c d h
  · rw [rotate];exact aux c b d h
  have e : quad P a b c d = quad P a b d c := by unfold quad;rw [sqMul_comm (cell P c)]
  rw [e,rotate];exact aux d b c h

def mixed (e : Fin 4 → Cell n) (i j : Fin 4) : Cell n := ((e i).1,(e j).2)

set_option maxHeartbeats 1200000 in
theorem isolate (hc : pairClosed P O) (e : Fin 4 → Cell n)
    (h : quad P (e 0) (e 1) (e 2) (e 3) ∉ O) (i j : Fin 4) :
    ∃ u : V K n, u ⋄ cell P (mixed e i j) ∉ O ∧
      ∀ a b, (a ≠ i ∨ b ≠ j) → u ⋄ cell P (mixed e a b) ∈ O := by
  have aux (p q r s : Fin 4)
      (hr : ∀ a : Fin 4, a ≠ p → a=q ∨ a=r ∨ a=s)
      (hs : ∀ a : Fin 4, a ≠ q → a=p ∨ a=r ∨ a=s)
      (he : quad P (e p) (e q) (e r) (e s) ∉ O) :
      ∃ u : V K n, u ⋄ cell P (mixed e p q) ∉ O ∧
        ∀ a b, (a ≠ p ∨ b ≠ q) → u ⋄ cell P (mixed e a b) ∈ O := by
    refine ⟨cell P (mixed e q p) ⋄ (cell P (e r) ⋄ cell P (e s)),?_,?_⟩
    · intro hh
      apply he
      rw [sqMul_comm,← sqMul_assoc,sqMul_comm] at hh
      unfold quad
      rw [sqMul_comm]
      have h' := hc (e r) (e s) _ (cross P (e p) (e q))
      rw [map_sub] at h'
      exact (O.sub_mem_iff_left hh).mp h'
    intro a b hab
    apply clash hc
    unfold mixed
    rcases hab with hh|hh
    · rcases hr _ hh with rfl|rfl|rfl <;> simp
    rcases hs _ hh with rfl|rfl|rfl <;> simp
  have diag' (p q r s : Fin 4)
      (hr : ∀ a : Fin 4, a ≠ p → a=q ∨ a=r ∨ a=s)
      (he : quad P (e p) (e q) (e r) (e s) ∉ O) :
      ∃ u : V K n, u ⋄ cell P (mixed e p p) ∉ O ∧
        ∀ a b, (a ≠ p ∨ b ≠ p) → u ⋄ cell P (mixed e a b) ∈ O := by
    refine ⟨cell P (e q) ⋄ (cell P (e r) ⋄ cell P (e s)),?_,?_⟩
    · rw [sqMul_comm,← sqMul_assoc];exact he
    intro a b hab
    apply clash hc
    unfold mixed
    rcases hab with hh|hh <;> rcases hr _ hh with rfl|rfl|rfl <;> simp
  have sw (a b c d) : quad P a b c d = quad P b a c d := by
    unfold quad;rw [sqMul_comm (cell P a)]
  have rear (a b c d) : quad P a b c d = quad P a b d c := by
    unfold quad;rw [sqMul_comm (cell P c)]
  fin_cases i <;> fin_cases j
  · apply diag' 0 1 2 3 (by decide)
    exact h
  · apply aux 0 1 2 3 (by decide) (by decide)
    exact h
  · apply aux 0 2 1 3 (by decide) (by decide)
    rw [rotate]
    exact h
  · apply aux 0 3 1 2 (by decide) (by decide)
    rw [rotate,rear]
    exact h
  · apply aux 1 0 2 3 (by decide) (by decide)
    rw [sw]
    exact h
  · apply diag' 1 0 2 3 (by decide)
    rw [sw]
    exact h
  · apply aux 1 2 0 3 (by decide) (by decide)
    rw [rotate,sw]
    exact h
  · apply aux 1 3 0 2 (by decide) (by decide)
    rw [rotate,sw,rear]
    exact h
  · apply aux 2 0 1 3 (by decide) (by decide)
    rw [sw,rotate]
    exact h
  · apply aux 2 1 0 3 (by decide) (by decide)
    rw [rotate,sw,rotate]
    exact h
  · apply diag' 2 0 1 3 (by decide)
    rw [sw,rotate]
    exact h
  · apply aux 2 3 0 1 (by decide) (by decide)
    rw [rotate,sw,rear,rotate]
    exact h
  · apply aux 3 0 1 2 (by decide) (by decide)
    rw [sw,rotate,rear]
    exact h
  · apply aux 3 1 0 2 (by decide) (by decide)
    rw [rotate,sw,rotate,rear]
    exact h
  · apply aux 3 2 0 1 (by decide) (by decide)
    rw [rotate,sw,rear,rotate,rear]
    exact h
  · apply diag' 3 0 1 2 (by decide)
    rw [sw,rotate,rear]
    exact h


theorem all_quad (hn : n < 16) (hc : pairClosed P O)
    (a b c d : Cell n) : quad P a b c d ∈ O := by
  classical
  by_contra h
  let e : Fin 4 → Cell n := ![a,b,c,d]
  choose u hu hv using isolate hc e h
  let v (x : Fin 4 × Fin 4) : localX P 1 := ⟨_,cell_mem P (mixed e x.1 x.2)⟩
  have hi : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro r hr j
    by_contra he
    let f := (sqMul (u j.1 j.2)).comp (localX P 1).subtype
    have eq := congrArg f hr
    rw [map_sum,map_zero,← add_sum_erase _ _ (mem_univ j)] at eq
    have hs : ∑ i ∈ univ.erase j, f (r i • v i) ∈ O := by
      apply O.sum_mem
      intro i h'
      rw [map_smul]
      exact O.smul_mem _ (hv _ _ _ _ (by
        have := (mem_erase.mp h').1
        by_contra! h''
        exact this (Prod.ext h''.1 h''.2)))
    have hj : f (r j • v j) ∈ O := (O.add_mem_iff_left hs).mp (eq ▸ O.zero_mem)
    rw [map_smul] at hj
    exact hu _ _ (cancel_scalar he hj)
  have hv := hi.fintype_card_le_finrank
  have hh : finrank K (localX P 1) ≤ n := by
    rw [dim_map embedLayer_injective]
    exact (Submodule.finrank_le _).trans_eq ((layer_finrank K n 1).trans (Nat.choose_one_right _))
  simp only [Fintype.card_prod,Fintype.card_fin] at hv
  omega

omit [CharZero K] in
theorem quartics (h : ∀ a b c d, quad P a b c d ∈ O) : localX P 4 ≤ O := by
  apply cells_next (a:=3)
  intro a
  change localX P 3 ≤ O.comap (sqMul (cell P a))
  apply cells_next (a:=2)
  intro b
  refine cells2 (U := (O.comap (sqMul (cell P a))).comap (sqMul (cell P b))) ?_
  intro c d
  change cell P a ⋄ (cell P b ⋄ (cell P c ⋄ cell P d)) ∈ O
  rw [← sqMul_assoc]
  exact h a b c d

theorem no_four (hn : n < 16) (hc : pairClosed P O) : localX P 4 ≤ O :=
  quartics (all_quad hn hc)


omit [CharZero K] in
theorem times_x {a b : ℕ} {x y} (hx : x ∈ localX P a) (hy : y ∈ localX P b) :
    x ⋄ y ∈ localX P (a+b) := by
  obtain ⟨_,⟨D,rfl⟩,rfl⟩ := hx
  obtain ⟨_,⟨E,rfl⟩,rfl⟩ := hy
  exact ⟨_,⟨mulOp D E,rfl⟩,by rw [embed_read,mulOp_val,slotMap_mul,embed_read,embed_read]⟩

omit [CharZero K] in
theorem full_x (h : Wave93.X P 2 = ⊤) : n.choose 4 ≤ finrank K (localX P 4) := by
  have hm (S : Face n) (hs : S.card=2) : unit K S ∈ localX P 2 := by
    let f : Layer K (Fin n) 2 := fun a => unit K S a.val
    refine ⟨f,by rw [h];exact Submodule.mem_top,?_⟩
    funext A
    by_cases he : A.card=2
    · exact embedLayer_sub f ⟨A,he⟩
    rw [embedLayer_ne f A he]
    simp [unit,show A ≠ S by grind]
  rw [← piv_card,← levels_card]
  apply card_le_card
  intro S hS
  have h4 := (mem_powersetCard.mp hS).2
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (by omega : 2 ≤ S.card)
  have e : unit K S ∈ localX P 4 := by
    have hh := times_x (hm T ht) (hm (S \ T) (by rw [card_sdiff_of_subset hT,h4,ht]))
    rwa [sqMul_basis,mulBasis,ite_eq_left disjoint_sdiff_self_right,union_sdiff_of_subset hT] at hh
  refine (mem_piv _ _).mpr ⟨_,e,by simp [unit],?_⟩
  intro A hA
  by_cases he : A=S
  · rw [he]
  simp [unit,he] at hA

theorem full_four {I : Type*} (L : I → Parent K n) (S : Finset I) (i : I)
    (hn : n < 16) (ha : n.choose 2 ≤ inp L S i 2) :
    n.choose 4 ≤ outp L S i 4 := by
  let A := slice (W L 2) S i
  let O := (slice (M L 4) S i).map embedLayer
  have e : A=⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm A.finrank_le
    ((layer_finrank K n 2).le.trans ha))
  have hc : pairClosed (L i) O := by
    intro a b q hq
    apply slice_prod L S i 2 _ _ _ hq
    change _ ∈ A.map embedLayer
    rw [e]
    refine ⟨read (L i) 2 (cellPair K a b),Submodule.mem_top,?_⟩
    rw [embed_read]
    exact slotMap_mul _ _ _
  have he : Wave93.X (L i) 2 = ⊤ := top_unique (e ▸ (show A ≤ Wave93.X (L i) 2 from
    (slice_actual L S i 2).2))
  have hu := (full_x he).trans (Submodule.finrank_mono (no_four hn hc))
  unfold O at hu
  rwa [dim_map embedLayer_injective] at hu

end Star

end PermAllN.Wave93B

