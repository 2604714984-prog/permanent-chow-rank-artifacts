module

public import PermR90P5Border.GridShadow
public import PermR90P5Border.TableTwist
public import PermR90P5Border.TenSieve

/-! A dual proof of the two-plane monomial test. For a forbidden ordered
diagonal (x,y), lift the x-coordinate to an annihilator of the first generic
plane, and the y-coordinate to one of the second. The two-directional polar
contraction vanishes on every generator, hence on every saturated limit.
This avoids diagonalizing an inclusion by elementary divisors. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Module LinearMap Finset Expansion IsLocalRing

variable {F k : Type*} [Field F] [Field k] {m : ℕ}
    {α : Type*} [Fintype α] [DecidableEq α] {T : Table F 5 m} {O : ValuationSubring F}

/-- The support condition for the whole saturated limit of the space of linear forms. -/
def CoordinatePlane (T : Table F 5 m) (O : ValuationSubring F)
    (I : Finset (Fin m)) (S : Finset (Cell 5)) :=
  ∀ x, x ∈ special O (residue O) residue_surjective (planes T I) ↔
    ∀ i, i ∉ S → x i = 0

theorem CoordinatePlane.mono {I J : Finset (Fin m)} {U V : Finset (Cell 5)}
    (hU : CoordinatePlane T O I U) (hV : CoordinatePlane T O J V) (h : I ⊆ J) :
    U ⊆ V := by
  intro a ha
  have hu : Pi.single a 1 ∈ special O (residue O) residue_surjective (planes T I) := by
    apply (hU _).mpr
    intro i hi
    simp [show i ≠ a from fun e => hi (e.symm ▸ ha)]
  by_contra hv
  have hz := (hV _).mp (special_mono _ _ _ (planes_mono T h) hu) a hv
  exact one_ne_zero ((Pi.single_eq_same a _).symm.trans hz)

/-- Lift one coordinate annihilator without hypotheses on a basis of the plane. -/
theorem lift_coordinate (O : ValuationSubring F) (π : O →+* k)
    (onto : Function.Surjective π) (E : Submodule F (α → F))
    (a : α) (h : ∀ x ∈ special O π onto E, x a = 0) :
    ∃ f : α → O, (∀ j, π (f j) = if j = a then 1 else 0) ∧
      ∀ x ∈ E, ∑ j, (f j : F) * x j = 0 := by
  obtain ⟨P, hP, hf⟩ := integral_projection O E
  refine ⟨fun j => (if j = a then 1 else 0) - P a j, ?_, ?_⟩
  · intro j
    have hz : π (P a j) = 0 := h _ ⟨fun i => P i j, hP j, rfl⟩
    simp [hz, apply_ite π]
  · intro x hx
    change ∑ j, O.subtype ((if j = a then 1 else 0) - P a j) * x j = 0
    simp only [map_sub, apply_ite O.subtype, map_one, map_zero, sub_mul,
      ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte,
      ValuationSubring.subtype_apply, hf x hx, sub_self]

namespace Quad

set_option maxRecDepth 3200

variable {R S : Type*} [CommRing R] [CommRing S]

def point (a : Cell 5) : Grid 5 := Pi.single a 1

/-- Six times the symmetric polarization matrix read by finite differences.
Off the diagonal this reads six times the coefficient. -/
def coeff (R : Type*) [CommRing R] (a b : Cell 5) : (Grid 5 → R) →ₗ[R] R :=
  (LinearMap.proj (point a)).comp (gridD R b)

theorem map_coeff (φ : R →+* S) (a b : Cell 5) (z : Grid 5 → R) :
    φ (coeff R a b z) = coeff S a b (fun i => φ (z i)) :=
  congrFun (map_gridD φ b z) (point a)

theorem point_apply (v : Cell 5 → F) (a : Cell 5) :
    linGrid v (point a) = v a := by
  unfold linGrid
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp [point]
  · intro i _ hi
    simp [point,hi]

theorem linear_eval (v : Parent F 5) (i : Fin 5) (a : Cell 5) :
    subprodVec v {i} (point a) = v i a := by
  rw [subprodVec, prod_singleton]
  exact point_apply _ _

theorem product_coeff (v : Parent F 5) {i j : Fin 5} (h : i ≠ j) (a b : Cell 5) :
    coeff F a b (subprodVec v {i,j}) = 6 * (v i b * v j a + v j b * v i a) := by
  have hs : ({i,j} : Finset (Fin 5)).card = 2 := by simp [h]
  have he : ({i,j} : Finset (Fin 5)).erase j = {i} := by ext; simp; grind
  change gridD F b (subprodVec v {i,j}) (point a) = _
  rw [diff_subprod_two _ _ hs, sum_pair h, he, erase_insert (by simp [h])]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, linear_eval]

def contract (f g : Cell 5 → R) : (Grid 5 → R) →ₗ[R] R :=
  ∑ a, ∑ b, (f a * g b) • coeff R a b

theorem contract_apply (f g : Cell 5 → R) (z : Grid 5 → R) :
    contract f g z = ∑ a, ∑ b, f a * g b * coeff R a b z := by
  simp only [contract, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem map_contract (φ : R →+* S) (f g : Cell 5 → R) (z : Grid 5 → R) :
    φ (contract f g z) = contract (fun a => φ (f a)) (fun b => φ (g b))
      (fun i => φ (z i)) := by
  simp only [contract_apply, map_sum, map_mul, map_coeff]

theorem contract_product (v : Parent F 5) {i j : Fin 5} (h : i ≠ j) (f g : Cell 5 → F) :
    contract f g (subprodVec v {i,j}) =
    6 * ((∑ a, f a * v j a) * (∑ b, g b * v i b) +
          (∑ a, f a * v i a) * (∑ b, g b * v j b)) := by
  rw [contract_apply, sum_mul, sum_mul, ← sum_add_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum, mul_sum, ← sum_add_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  rw [product_coeff v h]
  ring

theorem contract_single (a b : Cell 5) (z : Grid 5 → R) :
    contract (fun i => if i = a then 1 else 0) (fun i => if i = b then 1 else 0) z =
      coeff R a b z := by
  simp [contract_apply, ite_mul, mul_ite]


/-- The two functionals need not annihilate the same subspace. For each parent
it suffices for one of them to vanish on its whole plane. -/
theorem discard {I : Finset (Fin m)} (f g : Cell 5 → O)
    (h : ∀ i ∈ I, (∀ j, ∑ a, (f a : F) * T.L i j a = 0) ∨
                   (∀ j, ∑ b, (g b : F) * T.L i j b = 0))
    {z : Grid 5 → ResidueField O} (hz : z ∈ batch T O 2 I) :
    contract (fun a => residue O (f a)) (fun b => residue O (g b)) z = 0 := by
  obtain ⟨v, hv, rfl⟩ := hz
  rw [← map_contract]
  suffices h0 : contract f g v = 0 by rw [h0, map_zero]
  apply O.subtype_injective
  rw [map_contract, map_zero]
  have hle : genericBatch T 2 I ≤ ker (contract (fun i => O.subtype (f i))
      (fun i => O.subtype (g i))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,s⟩, rfl⟩
    apply mem_ker.mpr
    obtain ⟨a, b, hab, he⟩ := card_eq_two.mp s.property
    dsimp only
    rw [he, contract_product _ hab]
    rcases h i.val i.property with hi|hi <;> simp [hi]
  change contract (fun i => O.subtype (f i)) (fun i => O.subtype (g i)) (fun i => O.subtype (v i)) = 0
  exact mem_ker.mp (hle (show (fun i => O.subtype (v i)) ∈ genericBatch T 2 I from hv))

theorem coeff_forbidden {I J : Finset (Fin m)} {U V : Sieve.Grid}
    (hU : CoordinatePlane T O I U) (hV : CoordinatePlane T O J V)
    {a b : Cell 5} (ha : a ∉ U) (hb : b ∉ V)
    {z : Grid 5 → ResidueField O} (hz : z ∈ batch T O 2 (I ∪ J)) :
    coeff (ResidueField O) a b z = 0 := by
  obtain ⟨f,hf,hf'⟩ := lift_coordinate O (residue O) residue_surjective (planes T I) a
    (fun x hx => (hU x).mp hx a ha)
  obtain ⟨g,hg,hg'⟩ := lift_coordinate O (residue O) residue_surjective (planes T J) b
    (fun x hx => (hV x).mp hx b hb)
  rw [← contract_single]
  simp_rw [← hf, ← hg]
  apply discard f g _ hz
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact Or.inl (fun j => hf' _ (mem_planes h j))
  · exact Or.inr (fun j => hg' _ (mem_planes h j))

theorem coeff_unsupported {I : Finset (Fin m)} {U : Sieve.Grid}
    (hU : CoordinatePlane T O I U) {a : Cell 5} (ha : a ∉ U) (b : Cell 5)
    {z : Grid 5 → ResidueField O} (hz : z ∈ batch T O 2 I) :
    coeff (ResidueField O) a b z = 0 := by
  obtain ⟨f,hf,hf'⟩ := lift_coordinate O (residue O) residue_surjective (planes T I) a
    (fun x hx => (hU x).mp hx a ha)
  let g : Cell 5 → O := fun i => if i = b then 1 else 0
  have hg (i) : residue O (g i) = if i = b then 1 else 0 := by simp [g, apply_ite (residue O)]
  rw [← contract_single]
  simp_rw [← hf, ← hg]
  exact discard f g (fun i hi => Or.inl (fun j => hf' _ (mem_planes hi j))) hz

theorem singleton_eval (K : Type*) [Field K] (i j : Fin 5) (a : Cell 5) :
    boardVec K {i} {j} (point a) = if (i,j) = a then 1 else 0 := by
  let x : ↥({i} : Finset (Fin 5)) := ⟨i, mem_singleton_self _⟩
  let y : ↥({j} : Finset (Fin 5)) := ⟨j, mem_singleton_self _⟩
  have hx (w : ↥({i} : Finset (Fin 5))) : w = x := Subtype.ext (mem_singleton.mp w.property)
  have hy (w : ↥({j} : Finset (Fin 5))) : w = y := Subtype.ext (mem_singleton.mp w.property)
  let f : Matching ({i} : Finset (Fin 5)) {j} :=
    ⟨fun _ => y, fun _ => x, fun w => (hx w).symm, fun w => (hy w).symm⟩
  rw [boardVec, sum_eq_single_of_mem f (mem_univ _), prod_eq_single_of_mem x (mem_univ _)]
  · change ((point a (i,j)).val : K) = _
    by_cases he : (i,j) = a <;> simp [point, he]
  · exact fun w _ hw => (hw (hx w)).elim
  · exact fun e _ he => (he (Equiv.ext (fun w => hy (e w)))).elim

theorem erase_point {s : Finset (Fin 5)} (h : s.card = 2) {i : Fin 5} (hi : i ∈ s) :
    ∃ j, s.erase i = {j} := by
  exact card_eq_one.mp (by rw [card_erase_of_mem hi, h])

theorem board_coeff (K : Type*) [Field K] (p : Boards 5 2) (a b : Cell 5) :
    coeff K a b (frontVec K p) =
      if p.1.val = {a.1,b.1} ∧ p.2.val = {a.2,b.2} then 6 else 0 := by
  change gridD K b (boardVec K p.1.val p.2.val) (point a) = _
  rw [diff_board]
  split
  · rename_i h
    obtain ⟨i,hi⟩ := erase_point p.1.property h.1
    obtain ⟨j,hj⟩ := erase_point p.2.property h.2
    have hp : p.1.val = {i,b.1} := by
      rw [pair_comm, ← hi, insert_erase h.1]
    have hq : p.2.val = {j,b.2} := by
      rw [pair_comm, ← hj, insert_erase h.2]
    rw [Pi.smul_apply, smul_eq_mul, hi, hj, singleton_eval, hp, hq]
    split
    · rename_i he
      rw [← he, ite_eq_left (by exact ⟨rfl,rfl⟩), mul_one]
    · rename_i hn
      rw [mul_zero, ite_eq_right]
      intro he
      have hi' : i = a.1 := by
        have hcard : ({i,b.1} : Finset _).card = 2 := hp.symm ▸ p.1.property
        have hne : i ≠ b.1 := fun e => by simp [e] at hcard
        have : i ∈ ({a.1,b.1} : Finset _) := he.1 ▸ mem_insert_self _ _
        exact (mem_insert.mp this).resolve_right (by simpa using hne)
      have hj' : j = a.2 := by
        have hcard : ({j,b.2} : Finset _).card = 2 := hq.symm ▸ p.2.property
        have hne : j ≠ b.2 := fun e => by simp [e] at hcard
        have : j ∈ ({a.2,b.2} : Finset _) := he.2 ▸ mem_insert_self _ _
        exact (mem_insert.mp this).resolve_right (by simpa using hne)
      exact hn (Prod.ext hi' hj')
  · rename_i h
    rw [ite_eq_right]
    · rfl
    · rintro ⟨hr,hc⟩
      exact h (by simp [hr,hc])

theorem expansion_coeff (x : Boards 5 2 → F) (p : Boards 5 2) (a b : Cell 5)
    (hr : p.1.val = {a.1,b.1}) (hc : p.2.val = {a.2,b.2}) :
    coeff F a b (Heads.expansion F 2 x) = x p * 6 := by
  rw [Heads.expansion, Fintype.linearCombination_apply, map_sum,
    sum_eq_single_of_mem p (mem_univ _), map_smul, smul_eq_mul, board_coeff, ite_eq_left ⟨hr,hc⟩]
  intro q _ hq
  rw [map_smul, smul_eq_mul, board_coeff, ite_eq_right, mul_zero]
  rintro ⟨hr', hc'⟩
  exact hq (Prod.ext (Subtype.ext (hr'.trans hr.symm)) (Subtype.ext (hc'.trans hc.symm)))

theorem pair_eq {s : Finset (Fin 5)} (hs : s.card = 2) {i j : Fin 5}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) : s = {i,j} := by
  symm
  apply eq_of_subset_of_card_le _ (by simp [hs, hne])
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact hi
  · exact (mem_singleton.mp hx).symm ▸ hj

theorem other {s : Finset (Fin 5)} (hs : s.card = 2) {i : Fin 5}
    (hi : i ∈ s) : ∃ j ∈ s, i ≠ j := by
  obtain ⟨j,hj⟩ := erase_point hs hi
  exact ⟨j,(mem_erase.mp (show j ∈ s.erase i by rw [hj]; simp)).2,
    (mem_erase.mp (show j ∈ s.erase i by rw [hj]; simp)).1.symm⟩

theorem live_diagonal [CharZero F] {E : Submodule F (Grid 5 → F)}
    {p : Boards 5 2} (hp : p ∈ Heads.family E 2)
    {i j c d : Fin 5} (hi : i ∈ p.1.val) (hj : j ∈ p.1.val) (hij : i ≠ j)
    (hc : c ∈ p.2.val) (hd : d ∈ p.2.val) (hcd : c ≠ d) :
    ∃ z ∈ E, coeff F (i,c) (j,d) z ≠ 0 := by
  obtain ⟨x,hx,hxp,_⟩ := (Heads.mem_pivots _ _ _).mp hp
  refine ⟨Heads.expansion F 2 x, hx, ?_⟩
  rw [expansion_coeff x p _ _ (pair_eq p.1.property hi hj hij) (pair_eq p.2.property hc hd hcd)]
  exact mul_ne_zero hxp (by norm_num)

theorem plane_support [CharZero (ResidueField O)] {I : Finset (Fin m)} {U : Sieve.Grid}
    (hU : CoordinatePlane T O I U) {p : Boards 5 2}
    (hp : p ∈ Heads.family (batch T O 2 I) 2) :
    p.1.val ×ˢ p.2.val ⊆ U := by
  rintro ⟨i,c⟩ hic
  obtain ⟨hi,hc⟩ := mem_product.mp hic
  obtain ⟨j,hj,hij⟩ := other p.1.property hi
  obtain ⟨d,hd,hcd⟩ := other p.2.property hc
  obtain ⟨z,hz,hne⟩ := live_diagonal hp hi hj hij hc hd hcd
  by_contra h
  exact hne (coeff_unsupported hU h (j,d) hz)

end Quad

variable [CharZero (ResidueField O)]

theorem two_plane_family {i j : Fin m} {S U V : Sieve.Grid}
    (hS : CoordinatePlane T O {i,j} S) (hU : CoordinatePlane T O {i} U)
    (hV : CoordinatePlane T O {j} V) :
    Sieve.Fits (Heads.family (batch T O 2 {i,j}) 2) S U V := by
  constructor
  · exact fun _ hp _ hr _ hc => Quad.plane_support hS hp (mem_product.mpr ⟨hr,hc⟩)
  · intro p hp r hr s hs hrs c hc d hd hcd
    obtain ⟨z,hz,hne⟩ := Quad.live_diagonal hp hr hs hrs hc hd hcd
    by_contra! h
    exact hne (Quad.coeff_forbidden hU hV h.1 h.2 (by simpa using hz))

theorem two_plane_fits {i j : Fin m} {S U V : Sieve.Grid}
    (hS : CoordinatePlane T O {i,j} S) (hU : CoordinatePlane T O {i} U)
    (hV : CoordinatePlane T O {j} V) :
    ∃ A, A.card = hits T O 2 {i,j} ∧ Sieve.Fits A S U V :=
  ⟨_, Heads.card_family _ _, two_plane_family hS hU hV⟩

omit [CharZero (ResidueField O)] in
theorem same_pair {s t : Finset (Fin 5)} (hs : s.card = 2) (ht : t.card = 2)
    (h : 2 ≤ (s ∩ t).card) : s = t :=
  (eq_of_subset_of_card_le inter_subset_left (hs.le.trans h)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (ht.le.trans h))

omit [CharZero (ResidueField O)] in
theorem same_rectangle {U : Sieve.Grid} (hu : U.card = 5) {p q : Boards 5 2}
    (hp : p.1.val ×ˢ p.2.val ⊆ U) (hq : q.1.val ×ˢ q.2.val ⊆ U) : p = q := by
  have h := card_le_card (union_subset hp hq)
  have he := card_union_add_card_inter (p.1.val ×ˢ p.2.val) (q.1.val ×ˢ q.2.val)
  rw [hu] at h
  rw [product_inter_product, card_product, card_product, card_product,
    p.1.property, p.2.property, q.1.property, q.2.property] at he
  have hr := card_le_card (inter_subset_left : p.1.val ∩ q.1.val ⊆ p.1.val)
  have hc := card_le_card (inter_subset_left : p.2.val ∩ q.2.val ⊆ p.2.val)
  rw [p.1.property] at hr
  rw [p.2.property] at hc
  have hl : 3 ≤ (p.1.val ∩ q.1.val).card * (p.2.val ∩ q.2.val).card := by omega
  apply Prod.ext
  · apply Subtype.ext
    apply same_pair p.1.property q.1.property
    have := hl.trans (Nat.mul_le_mul_left _ hc)
    omega
  · apply Subtype.ext
    apply same_pair p.2.property q.2.property
    have := hl.trans (Nat.mul_le_mul_right _ hr)
    omega

theorem single_hits_le {i : Fin m} {U : Sieve.Grid}
    (hU : CoordinatePlane T O {i} U) (hu : U.card = 5) : hits T O 2 {i} ≤ 1 := by
  rw [hits, ← Heads.card_family]
  exact card_le_one.mpr (fun _ hp _ hq =>
    same_rectangle hu (Quad.plane_support hU hp) (Quad.plane_support hU hq))

end PermR90P5Border.Bridge

