module

public import PermR90P5Border.Batch

/-!
We take an integral finite-difference derivative on the common grid.  The
four samples give six times differentiation on cubics, with no denominators
and no evaluation of a fraction-field summand in the residue field.
-/

@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Rank Expansion Finset Module LinearMap
variable {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] {K : Type*} [Field K]

def diffSix (x : R) (f : Fin 6 → R) :=
  (-3*x^2+12*x-11)*f 0 + (9*x^2-30*x+18)*f 1 +
  (-9*x^2+24*x-9)*f 2 + (3*x^2-6*x+2)*f 3

def gridD (R : Type*) [CommRing R] (g : Cell 5) :
    (Grid 5 → R) →ₗ[R] (Grid 5 → R) where
  toFun f i := diffSix ((i g).val : R) (fun t => f (Function.update i g t))
  map_add' f f' := by
    funext i
    simp only [diffSix,Pi.add_apply]
    ring
  map_smul' a f := by
    funext i
    simp only [diffSix,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem map_gridD (φ : R →+* S) (g : Cell 5) (f : Grid 5 → R) :
    (fun i => φ (gridD R g f i)) = gridD S g (fun i => φ (f i)) := by
  funext i
  simp [gridD,diffSix,map_ofNat]

theorem diffSix_cubic (a b c d e f x : R) :
    diffSix x (fun t => (a * t.val + b) * ((c * t.val + d) * (e * t.val + f))) =
      6 * (a * ((c*x+d)*(e*x+f)) + c * ((a*x+b)*(e*x+f)) + e * ((a*x+b)*(c*x+d))) := by
  simp [diffSix]
  ring

def linGrid (v : Cell 5 → K) (i : Grid 5) : K := ∑ h, v h * (i h).val

theorem linGrid_update (v : Cell 5 → K) (i : Grid 5) (g : Cell 5) (t : Fin 6) :
    linGrid v (Function.update i g t) =
      v g * t.val + (linGrid v i - v g * (i g).val) := by
  unfold linGrid
  rw [← add_sum_erase _ _ (mem_univ g),← add_sum_erase univ (fun h => v h * (i h).val) (mem_univ g)]
  rw [Function.update_self,add_sub_cancel_left]
  congr 1
  apply sum_congr rfl
  intro h hh
  rw [Function.update_of_ne (mem_erase.mp hh).1]

theorem diff_subprod (v : Parent K 5) (s : Finset (Fin 5)) (h : s.card = 3) (g : Cell 5) :
    gridD K g (subprodVec v s) =
      (6 : K) • ∑ j ∈ s, v j g • subprodVec v (s.erase j) := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp h
  funext i
  change diffSix ((i g).val : K) (fun t => ∏ j ∈ ({a,b,c} : Finset (Fin 5)),
    linGrid (v j) (Function.update i g t)) = _
  simp only [linGrid_update]
  have hb : ({a,b,c} : Finset (Fin 5)).erase b = {a,c} := by
    ext x; simp; grind
  have hc : ({a,b,c} : Finset (Fin 5)).erase c = {a,b} := by
    ext x; simp; grind
  simp [hab,hac,hbc,subprodVec,hb,hc,linGrid]
  rw [diffSix_cubic]
  ring

theorem differential_special (O : ValuationSubring K) {k : Type*} [Field k]
    (π : O →+* k) (onto : Function.Surjective π)
    (E G : Submodule K (Grid 5 → K)) (g : Cell 5)
    (h : ∀ f ∈ E, gridD K g f ∈ G) :
    ∀ f ∈ special O π onto E, gridD k g f ∈ special O π onto G := by
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨gridD O g v, ?_, map_gridD π g v⟩
  change (fun i => O.subtype (gridD O g v i)) ∈ G
  rw [map_gridD O.subtype g v]
  exact h _ hv

theorem diffSix_quad (a b c d x : R) :
    diffSix x (fun t => (a * t.val + b) * (c * t.val + d)) =
      6 * (a * (c*x+d) + c * (a*x+b)) := by
  simpa using diffSix_cubic a b c d 0 1 x

theorem diff_subprod_two (v : Parent K 5) (s : Finset (Fin 5)) (h : s.card = 2) (g : Cell 5) :
    gridD K g (subprodVec v s) =
      (6 : K) • ∑ j ∈ s, v j g • subprodVec v (s.erase j) := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h
  funext i
  change diffSix ((i g).val : K) (fun t => ∏ j ∈ ({a,b} : Finset (Fin 5)),
    linGrid (v j) (Function.update i g t)) = _
  simp only [linGrid_update]
  have hb : ({a,b} : Finset (Fin 5)).erase b = {a} := by
    ext x; simp; grind
  simp [hab,subprodVec,hb,linGrid]
  rw [diffSix_quad]
  ring

theorem diff_generic (T : Table K 5 m) (I : Finset (Fin m)) (g : Cell 5) {d : ℕ}
    (hd : d = 2 ∨ d = 3) :
    ∀ f ∈ genericBatch T d I, gridD K g f ∈ genericBatch T (d-1) I := by
  suffices genericBatch T d I ≤ Submodule.comap (gridD K g) (genericBatch T (d-1) I) from
    fun _ h => this h
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,s⟩,rfl⟩
  change gridD K g (subprodVec (T.L i.val) s.val) ∈ genericBatch T (d-1) I
  have h : gridD K g (subprodVec (T.L i.val) s.val) =
      (6 : K) • ∑ j ∈ s.val, T.L i.val j g • subprodVec (T.L i.val) (s.val.erase j) := by
    rcases hd with h | h
    · exact diff_subprod_two _ _ (s.property.trans h) _
    · exact diff_subprod _ _ (s.property.trans h) _
  rw [h]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  exact generic_mem T _ i.property ⟨s.val.erase j,by rw [card_erase_of_mem hj,s.property]⟩

open IsLocalRing

theorem diff_batch (T : Table K 5 m) (O : ValuationSubring K) (I : Finset (Fin m)) (g : Cell 5) :
    ∀ f ∈ batch T O 3 I, gridD (ResidueField O) g f ∈ batch T O 2 I :=
  differential_special O _ _ _ _ g (diff_generic T I g (Or.inr rfl))

theorem diff_batch_two (T : Table K 5 m) (O : ValuationSubring K) (I : Finset (Fin m)) (g : Cell 5) :
    ∀ f ∈ batch T O 2 I, gridD (ResidueField O) g f ∈ batch T O 1 I :=
  differential_special O _ _ _ _ g (diff_generic T I g (Or.inl rfl))

section MatchingDerivative

variable {r c : Finset (Fin 5)}

/-- A matching after deletion indexes the same terms as matchings
containing one fixed edge before deletion. -/
def dropIndex (x : ↥r) : ↥(r.erase x.val) ≃ {j : ↥r // j ≠ x} where
  toFun j := ⟨⟨j.val,(mem_erase.mp j.property).2⟩,fun h =>
    (mem_erase.mp j.property).1 (congrArg Subtype.val h)⟩
  invFun j := ⟨j.val.val,mem_erase.mpr ⟨fun h => j.property (Subtype.ext h),j.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def dropEdge (x : ↥r) (y : ↥c) (f : Matching r c) (h : f x = y) :
    Matching (r.erase x.val) (c.erase y.val) :=
  ((dropIndex x).trans (Equiv.subtypeEquiv f (p := fun j => j ≠ x)
    (q := fun k => k ≠ y) (fun j => by rw [← h, Ne, Ne, f.injective.eq_iff]))).trans
    (dropIndex y).symm

def addEdgeFn (x : ↥r) (y : ↥c) (u : Matching (r.erase x.val) (c.erase y.val)) (j : ↥r) : ↥c :=
  if h : j = x then y else (dropIndex y (u ((dropIndex x).symm ⟨j,h⟩))).val

theorem addEdge_inj (x : ↥r) (y : ↥c) (u : Matching (r.erase x.val) (c.erase y.val)) :
    Function.Injective (addEdgeFn x y u) := by
  intro a b
  unfold addEdgeFn
  split <;> split
  · grind
  · intro h
    exact ((dropIndex y _).property h.symm).elim
  · intro h
    exact ((dropIndex y _).property h).elim
  · intro h
    exact congrArg Subtype.val ((dropIndex x).symm.injective (u.injective
      ((dropIndex y).injective (Subtype.ext h))))

def addEdge (x : ↥r) (y : ↥c) (u : Matching (r.erase x.val) (c.erase y.val)) : Matching r c :=
  Equiv.ofBijective (addEdgeFn x y u) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨addEdge_inj x y u,by
      have e := Fintype.card_congr u
      rw [Fintype.card_coe,Fintype.card_coe] at e ⊢
      have h := card_erase_add_one x.property
      have h' := card_erase_add_one y.property
      omega⟩)

theorem addEdge_apply (x : ↥r) (y : ↥c) (u : Matching (r.erase x.val) (c.erase y.val)) :
    addEdge x y u x = y := by
  change addEdgeFn x y u x = _
  simp [addEdgeFn]

theorem drop_add (x : ↥r) (y : ↥c) (u : Matching (r.erase x.val) (c.erase y.val)) :
    dropEdge x y (addEdge x y u) (addEdge_apply x y u) = u := by
  apply Equiv.ext
  intro j
  apply (dropIndex y).injective
  rw [dropEdge,Equiv.trans_apply,Equiv.apply_symm_apply]
  apply Subtype.ext
  change addEdgeFn x y u (dropIndex x j).val = _
  rw [addEdgeFn,dite_eq_right (dropIndex x j).property]
  simp only [Subtype.coe_eta,Equiv.symm_apply_apply]

theorem add_drop (x : ↥r) (y : ↥c) (f : Matching r c) (h : f x = y) :
    addEdge x y (dropEdge x y f h) = f := by
  apply Equiv.ext
  intro j
  by_cases hj : j = x
  · rw [hj,addEdge_apply,h]
  change addEdgeFn x y _ j = _
  rw [addEdgeFn,dite_eq_right hj,dropEdge,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.trans_apply,
    Equiv.apply_symm_apply]
  rfl

def matchingWord (K : Type*) [Field K] (f : Matching r c) (i : Grid 5) : K :=
  ∏ j : ↥r, ((i (j.val,(f j).val)).val : K)

theorem matchingWord_add (K : Type*) [Field K] (x : ↥r) (y : ↥c)
    (u : Matching (r.erase x.val) (c.erase y.val)) (i : Grid 5) :
    matchingWord K (addEdge x y u) i = ((i (x.val,y.val)).val : K) * matchingWord K u i := by
  rw [matchingWord,← mul_prod_erase _ _ (mem_univ x), addEdge_apply]
  congr 1
  symm
  apply prod_bij (fun j _ => (dropIndex x j).val)
  · exact fun j _ => mem_erase.mpr ⟨(dropIndex x j).property,mem_univ _⟩
  · exact fun _ _ _ _ h => (dropIndex x).injective (Subtype.ext h)
  · intro j hj
    obtain ⟨a,ha⟩ := (dropIndex x).surjective ⟨j,(mem_erase.mp hj).1⟩
    exact ⟨a,mem_univ _,congrArg Subtype.val ha⟩
  · intro j _
    change _ = ((i (j.val,(addEdgeFn x y u (dropIndex x j).val).val)).val : K)
    rw [addEdgeFn,dite_eq_right (dropIndex x j).property]
    simp only [Subtype.coe_eta,Equiv.symm_apply_apply]
    rfl

theorem matchingWord_outside (K : Type*) [Field K] (f : Matching r c) (g : Cell 5)
    (h : ∀ j : ↥r, (j.val,(f j).val) ≠ g) (i : Grid 5) (t : Fin 6) :
    matchingWord K f (Function.update i g t) = matchingWord K f i :=
  prod_congr rfl fun j _ => by rw [Function.update_of_ne (h j)]

theorem matchingWord_zero (K : Type*) [Field K] (f : Matching r c) (g : Cell 5)
    (h : ∀ j : ↥r, (j.val,(f j).val) ≠ g) :
    gridD K g (matchingWord K f) = 0 := by
  funext i
  change diffSix ((i g).val : K) (fun t => matchingWord K f (Function.update i g t)) = 0
  simp only [matchingWord_outside K f g h,diffSix]
  ring

theorem diff_matchingWord (K : Type*) [Field K] (x : ↥r) (y : ↥c)
    (u : Matching (r.erase x.val) (c.erase y.val)) :
    gridD K (x.val,y.val) (matchingWord K (addEdge x y u)) = (6 : K) • matchingWord K u := by
  funext i
  have h (j : ↥(r.erase x.val)) : (j.val,(u j).val) ≠ (x.val,y.val) :=
    fun h => (mem_erase.mp j.property).1 (congrArg Prod.fst h)
  change diffSix ((i (x.val,y.val)).val : K)
    (fun t => matchingWord K (addEdge x y u) (Function.update i (x.val,y.val) t)) = _
  simp [matchingWord_add,matchingWord_outside K u _ h,diffSix]
  ring

theorem boardVec_sum (K : Type*) [Field K] (r c : Finset (Fin 5)) :
    boardVec K r c = ∑ f : Matching r c, matchingWord K f := by
  funext i
  rw [Finset.sum_apply]
  rfl

theorem diff_board_hit (K : Type*) [Field K] (x : ↥r) (y : ↥c) :
    gridD K (x.val,y.val) (boardVec K r c) =
    (6 : K) • boardVec K (r.erase x.val) (c.erase y.val) := by
  rw [boardVec_sum,boardVec_sum,map_sum,Finset.smul_sum,
    ← sum_filter_of_ne (p := fun f : Matching r c => f x = y)]
  · symm
    apply sum_bij (fun u _ => addEdge x y u)
    · exact fun u _ => mem_filter.mpr ⟨mem_univ _,addEdge_apply x y u⟩
    · intro u _ v _ h
      rw [← drop_add x y u,← drop_add x y v]
      have he : (⟨addEdge x y u,addEdge_apply x y u⟩ : {f : Matching r c // f x = y}) =
          ⟨addEdge x y v,addEdge_apply x y v⟩ := Subtype.ext h
      exact congrArg (fun f : {f : Matching r c // f x = y} => dropEdge x y f.val f.property) he
    · intro f hf
      exact ⟨dropEdge x y f (mem_filter.mp hf).2,mem_univ _,add_drop x y f _⟩
    · exact fun u _ => (diff_matchingWord K x y u).symm
  · intro f _ h
    by_contra hn
    apply h
    apply matchingWord_zero
    intro j hj
    have e : j = x := Subtype.ext (congrArg Prod.fst hj)
    exact hn (e ▸ Subtype.ext (congrArg Prod.snd hj) : f x = y)

theorem diff_board_miss (K : Type*) [Field K] (r c : Finset (Fin 5)) (g : Cell 5)
    (h : ¬(g.1 ∈ r ∧ g.2 ∈ c)) : gridD K g (boardVec K r c) = 0 := by
  rw [boardVec_sum,map_sum]
  apply sum_eq_zero
  intro f _
  apply matchingWord_zero
  rintro j rfl
  exact h ⟨j.property,(f j).property⟩

theorem diff_board (K : Type*) [Field K] (r c : Finset (Fin 5)) (g : Cell 5) :
    gridD K g (boardVec K r c) =
      if g.1 ∈ r ∧ g.2 ∈ c then (6 : K) • boardVec K (r.erase g.1) (c.erase g.2) else 0 := by
  split
  · rename_i h
    exact diff_board_hit K ⟨g.1,h.1⟩ ⟨g.2,h.2⟩
  · exact diff_board_miss K r c g ‹_›

end MatchingDerivative
end PermR90P5Border.Bridge

