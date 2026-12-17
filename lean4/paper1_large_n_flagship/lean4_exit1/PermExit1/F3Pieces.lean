module

public import PermExit1.F3Adj

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Bridge

variable {K : Type*} [Field K] {n j : ℕ}

abbrev Sites (n : ℕ) := Finset (Fin n)
abbrev Ambient (K : Type*) [Field K] (n : ℕ) := Submodule K (Sq K (Fin n))

/-- Full coordinates, extended by zero outside the indicated degree. -/
def graded (V : Space K n j) : Ambient K n := V.map embedLayer

/-- Strip the fixed pattern; unused coordinates are identically zero. -/
def peel (K : Type*) [Field K] (H F : Sites n) : Sq K (Fin n) →ₗ[K] Sq K (Fin n) where
  toFun x S := if Disjoint S H then x (S ∪ F) else 0
  map_add' x y := by ext; simp [ite_add_ite]
  map_smul' c x := by ext; simp [mul_ite]

theorem peel_apply (H F : Sites n) (x : Sq K (Fin n)) (S : Sites n) :
    peel K H F x S = if Disjoint S H then x (S ∪ F) else 0 := rfl

theorem peel_value (H : Sites n) (x : Sq K (Fin n)) (S : Sites n) :
    peel K H (S ∩ H) x (S \ H) = x S := by
  rw [peel_apply, ite_eq_left disjoint_sdiff_self_left, sdiff_union_inter]

def pure (R : Sites n) (W : Ambient K n) : Ambient K n :=
  W ⊓ Submodule.span K {v | ∃ S : Sites n, Disjoint S R ∧ v = unit K S}

theorem pure_zero {R : Sites n} {W : Ambient K n} {w : Sq K (Fin n)} (hw : w ∈ pure R W)
    (S : Sites n) (h : ¬ Disjoint S R) : w S = 0 := by
  have he := hw.2
  clear hw
  induction he using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T,hT,rfl⟩ := hx
    exact ite_eq_right (show S ≠ T from fun e ↦ h (e.symm ▸ hT))
  | zero => rfl
  | add _ _ _ _ a b => simp [a,b]
  | smul _ _ _ a => simp [a]

def query (i : Fin n) (Y : Ambient K n) : Ambient K n × Ambient K n :=
  (Y.map (peel K {i} {i}), (Y ⊓ ker (peel K {i} {i})).map (peel K {i} ∅))

def slice (i : Fin n) (V : Space K n j) := query i (graded V)

theorem peel_degree (H F : Sites n) (hF : F ⊆ H) (V : Space K n j)
    (x : Sq K (Fin n)) (hx : x ∈ graded V) (S : Sites n)
    (hs : S.card + F.card ≠ j ∨ ¬ Disjoint S H) : peel K H F x S = 0 := by
  obtain ⟨y,_,rfl⟩ := hx
  rw [peel_apply]
  split
  next hd =>
    apply embedLayer_ne
    rw [card_union_of_disjoint (disjoint_of_subset_right hF hd)]
    exact hs.resolve_right (not_not.mpr hd)
  next => rfl

abbrev Pattern (H : Sites n) := {F : Sites n // F ⊆ H}

structure FewFirst (H : Sites n) where
  d : ℕ
  enum : Fin d ≃ Pattern H
  prior : ∀ a b, (enum a).val.card < (enum b).val.card → a < b

variable {H : Sites n} (o : FewFirst H)

def pieces (K : Type*) [Field K] (o : FewFirst H) (a : Fin o.d) :=
  peel K H (o.enum a).val

def priorSpace (o : FewFirst H) (V : Ambient K n) (a : Fin o.d) :=
  «prefix» (pieces K o) V a.castSucc

def piece (o : FewFirst H) (V : Ambient K n) (a : Fin o.d) :=
  (priorSpace o V a).map (pieces K o a)

theorem prior_zero (V : Ambient K n) (a : Fin o.d) {x : Sq K (Fin n)}
    (hx : x ∈ priorSpace o V a) (S : Sites n)
    (h : o.enum.symm ⟨S ∩ H,inter_subset_right⟩ < a) : x S = 0 := by
  have hz := (mem_prefix _ _ _ _ |>.mp hx).2 _ (show
    (o.enum.symm ⟨S ∩ H,inter_subset_right⟩).val < a.castSucc.val from h)
  rw [mem_ker,pieces,Equiv.apply_symm_apply] at hz
  rw [← peel_value H x S, hz]
  rfl

theorem pieceSum (V : Ambient K n) : ∑ a, finrank K (piece o V a) = finrank K V := by
  have hin : V ⊓ ⨅ i, ker (pieces K o i) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have he : x ∈ ⨅ i, ker (pieces K o i) := hx.2
    simp only [Submodule.mem_iInf] at he
    apply (Submodule.mem_bot K).mpr
    funext S
    obtain ⟨i,hi⟩ := o.enum.surjective ⟨S ∩ H,inter_subset_right⟩
    have hz := mem_ker.mp (he i)
    rw [pieces,hi] at hz
    rw [← peel_value H x S, hz]
    rfl
  have h := prefix_sum (pieces K o) V
  rw [hin,finrank_bot,add_zero] at h
  refine (sum_congr rfl ?_).trans h
  intro a _
  rw [rk, range_domRestrict]
  rfl

def mask (K : Type*) [Field K] (i : Fin n) (b : Bool) : Sq K (Fin n) →ₗ[K] Sq K (Fin n) where
  toFun x S := if decide (i ∈ S) = b then x S else 0
  map_add' _ _ := by ext; simp [ite_add_ite]
  map_smul' _ _ := by ext; simp [mul_ite]

theorem maskComm (i : Fin n) (hi : i ∉ H) (b : Bool) (a : Fin o.d) (x : Sq K (Fin n)) :
    mask K i b (pieces K o a x) = pieces K o a (mask K i b x) := by
  have h : i ∉ (o.enum a).val := fun e ↦ hi ((o.enum a).property e)
  funext S
  by_cases hd : Disjoint S H <;> simp [mask,pieces,peel_apply,h,hd]

theorem maskSum (i : Fin n) (hi : i ∉ H) (b : Bool) (V : Ambient K n) :
    ∑ a, finrank K ((piece o V a).map (mask K i b)) ≤ finrank K (V.map (mask K i b)) := by
  rw [← pieceSum o (V.map _)]
  apply sum_le_sum
  intro a _
  apply Submodule.finrank_mono
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨mask K i b x, ?_, (maskComm o i hi b a x).symm⟩
  have he := (mem_prefix _ _ _ _).mp hx
  apply (mem_prefix _ _ _ _).mpr
  refine ⟨⟨x,he.1,rfl⟩,fun l hl ↦ ?_⟩
  rw [mem_ker, ← maskComm o i hi, mem_ker.mp (he.2 l hl), map_zero]

def mix (i : Fin n) (V : Ambient K n) : ℤ :=
  (finrank K (V.map (mask K i true)) : ℤ) + finrank K (V.map (mask K i false)) - finrank K V

theorem tauPiece (i : Fin n) (hi : i ∉ H) (V : Ambient K n) :
    (∑ a, finrank K (piece o V a)) = finrank K V ∧ ∑ a, mix i (piece o V a) ≤ mix i V := by
  refine ⟨pieceSum o V, ?_⟩
  unfold mix
  rw [sum_sub_distrib, sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, pieceSum]
  rw [sub_le_sub_iff_right]
  exact_mod_cast add_le_add (maskSum o i hi true V) (maskSum o i hi false V)

end PermExit1.F3
