module

public import PermR90P5Border.TwoPlane

/-! The torus degeneration in quadratic coordinates. A denominator-free inverse
polarization on the grid transfers each weight projection from the saturated
matrix space back to the very same saturated batch. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Module LinearMap Finset Expansion IsLocalRing

variable {F K : Type*} [Field F] [Field K] {m : ℕ}
    {R S : Type*} [CommRing R] [CommRing S]

namespace Quad

abbrev Query := Cell 5 × Cell 5

def weightsR (i : Fin 5) := 2^i.val
def weightsC (j : Fin 5) := 32 * 2^j.val
def pairWeight (a b : Fin 5 → ℕ) (q : Query) := cellWeight a b q.1 + cellWeight a b q.2

theorem separate : Function.Injective (cellWeight weightsR weightsC) := by
  intro g h he
  let f : Cell 5 → Boards 5 1 := fun a =>
    (⟨{a.1}, card_singleton _⟩, ⟨{a.2}, card_singleton _⟩)
  have hh (a : Cell 5) : Heads.weight (f a) = cellWeight weightsR weightsC a := by
    simp [Heads.weight, Heads.rowWeight, f, cellWeight, weightsR, weightsC]
  have eq := Heads.weight_injective 1 ((hh g).trans (he.trans (hh h).symm))
  exact Prod.ext (singleton_injective (congrArg (fun p : Boards 5 1 => p.1.val) eq))
    (singleton_injective (congrArg (fun p : Boards 5 1 => p.2.val) eq))

def probe (R : Type*) [CommRing R] : (Grid 5 → R) →ₗ[R] (Query → R) :=
  LinearMap.pi (fun q => coeff R q.1 q.2)

theorem probe_apply (f : Grid 5 → R) (q : Query) :
    probe R f q = coeff R q.1 q.2 f := rfl

theorem map_probe (φ : R →+* S) (f : Grid 5 → R) :
    (fun q => φ (probe R f q)) = probe S (fun i => φ (f i)) :=
  funext fun q => map_coeff φ q.1 q.2 f

def restore (x : Query → R) (i : Grid 5) :=
  ∑ a, ∑ b, (i a).val * ((i b).val : R) * x (a,b)

theorem map_restore (φ : R →+* S) (x : Query → R) :
    (fun i => φ (restore x i)) = restore (fun q => φ (x q)) := by
  funext i
  simp only [restore, map_sum, map_mul, map_natCast]

set_option maxRecDepth 3200 in
theorem restore_probe_pair (v : Parent F 5) {s : Finset (Fin 5)} (hs : s.card = 2) :
    restore (probe F (subprodVec v s)) = (12 : F) • subprodVec v s := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hs
  funext i
  let x : Cell 5 → F := fun c => (i c).val
  rw [show restore (probe F (subprodVec v {a,b})) i =
      contract x x (subprodVec v {a,b}) from (contract_apply x x (subprodVec v {a,b})).symm,
      contract_product v hab, Pi.smul_apply, smul_eq_mul, subprodVec, prod_pair hab]
  have he (j : Fin 5) : ∑ c, x c * v j c = ∑ c, v j c * (i c).val :=
    sum_congr rfl fun c _ => mul_comm _ _
  rw [he,he]
  ring

theorem restore_probe_generic (T : Table F 5 m) (I : Finset (Fin m)) {x : Grid 5 → F}
    (hx : x ∈ genericBatch T 2 I) :
    restore (probe F x) = (12 : F) • x := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,s⟩,rfl⟩ := hz
    exact restore_probe_pair _ s.property
  | zero =>
    funext i
    simp [restore]
  | add x y _ _ hx hy =>
    rw [map_add, smul_add, ← hx, ← hy]
    funext i
    simp only [restore, Pi.add_apply, mul_add, sum_add_distrib]
  | smul c x _ hx =>
    rw [map_smul, smul_comm, ← hx]
    funext i
    simp only [restore, Pi.smul_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring

theorem two_word (K : Type*) [Field K] {r c : Finset (Fin 5)}
    (f : Matching r c) :
    ∃ v : Parent K 5, matchingWord K f = subprodVec v r := by
  let i : Fin 5 → Cell 5 := fun a => if ha : a ∈ r then (a, (f ⟨a,ha⟩).val) else (a,a)
  let v : Parent K 5 := fun a => Pi.single (i a) 1
  refine ⟨v, ?_⟩
  funext z
  have hd (a) : ∑ g, v a g * (z g).val = ((z (i a)).val : K) := by
    rw [sum_eq_single_of_mem (i a) (mem_univ _)]
    · simp [v]
    · intro g _ hg
      simp [v,hg]
  simp only [matchingWord, subprodVec, hd]
  rw [prod_subtype r (p := fun j => j ∈ r) (F := inferInstance) (fun _ => Iff.rfl)]
  apply prod_congr rfl
  intro a _
  simp [i,a.property]

theorem restore_probe_front (K : Type*) [Field K] (p : Boards 5 2) :
    restore (probe K (frontVec K p)) = (12 : K) • frontVec K p := by
  rw [frontVec, boardVec_sum, map_sum, smul_sum]
  have he {ι : Type} [Fintype ι] (v : ι → Query → K) :
      restore (∑ i, v i) = ∑ i, restore (v i) := by
    funext j
    simp only [restore, Finset.sum_apply, mul_sum]
    rw [sum_comm (s := (univ : Finset ι))]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  apply sum_congr rfl
  intro f _
  obtain ⟨v,hv⟩ := two_word K f
  rw [hv, restore_probe_pair _ p.1.property]

theorem probe_batch (T : Table F 5 m) (O : ValuationSubring F) (I : Finset (Fin m))
    {x : Grid 5 → ResidueField O} (hx : x ∈ batch T O 2 I) :
    probe (ResidueField O) x ∈ special O (residue O) residue_surjective
      ((genericBatch T 2 I).map (probe F)) := by
  obtain ⟨z,hz,rfl⟩ := hx
  refine ⟨probe O z, ?_, map_probe _ _⟩
  exact ⟨_, hz, (map_probe O.subtype z).symm⟩

theorem restore_batch (T : Table F 5 m) (O : ValuationSubring F) (I : Finset (Fin m))
    {x : Query → ResidueField O} (hx : x ∈ special O (residue O) residue_surjective
      ((genericBatch T 2 I).map (probe F))) :
    restore x ∈ batch T O 2 I := by
  obtain ⟨z,⟨v,hv,hz⟩,rfl⟩ := hx
  refine ⟨restore z, ?_, map_restore _ _⟩
  change (fun i => O.subtype (restore z i)) ∈ _
  rw [map_restore, ← show probe F v = (fun q => O.subtype (z q)) from hz,
    restore_probe_generic T I hv]
  exact Submodule.smul_mem _ _ hv

end Quad

namespace SlowParameter
open Quad

variable {O : ValuationSubring F} (p : SlowParameter O (residue O) K)
    (a b : Fin 5 → ℕ) (T : Table F 5 m) (I : Finset (Fin m))

theorem scaled_probe (i : Fin m) (s : Level 5 2) :
    probe K (subprodVec ((p.twist a b T).L i) s.val) =
    p.scale (pairWeight a b) (probe F (subprodVec (T.L i) s.val)) := by
  obtain ⟨j,l,hjl,he⟩ := card_eq_two.mp s.property
  rw [he]
  funext q
  rw [probe_apply, product_coeff _ hjl, scale, probe_apply, product_coeff _ hjl]
  simp only [twist, scale, pairWeight, pow_add, map_mul, map_add, map_ofNat]
  ring

theorem probe_twist :
    (genericBatch (p.twist a b T) 2 I).map (probe K) =
    p.move (pairWeight a b) ((genericBatch T 2 I).map (probe F)) := by
  simp only [genericBatch, Submodule.map_span, ← Set.range_comp, Function.comp_def,
    move_span, scaled_probe]

theorem fixed_pair (d : ℕ → ResidueField p.ring) {x : Grid 5 → ResidueField p.ring}
    (hx : x ∈ batch (p.twist a b T) p.ring 2 I) :
    restore (fun q => d (pairWeight a b q) * probe (ResidueField p.ring) x q) ∈
      batch (p.twist a b T) p.ring 2 I := by
  have h := probe_batch _ _ _ hx
  rw [p.probe_twist] at h
  apply restore_batch
  rw [p.probe_twist]
  exact p.limit_fixed residue_surjective _ _ d _ h

end SlowParameter

namespace Quad

theorem pair_eq_weight (p : Boards 5 2) (q : Query)
    (hr : p.1.val = {q.1.1,q.2.1}) (hc : p.2.val = {q.1.2,q.2.2}) :
    pairWeight weightsR weightsC q = Heads.weight p := by
  have hr' : q.1.1 ≠ q.2.1 := by
    intro h
    have hh := p.1.property
    simp [hr,h] at hh
  have hc' : q.1.2 ≠ q.2.2 := by
    intro h
    have hh := p.2.property
    simp [hc,h] at hh
  rw [Heads.weight, hr, hc, Heads.rowWeight, Heads.rowWeight, sum_pair hr', sum_pair hc']
  unfold pairWeight cellWeight weightsR weightsC
  ring

theorem select_board (x : Boards 5 2 → F) (p : Boards 5 2) :
    (fun q => (if pairWeight weightsR weightsC q = Heads.weight p then (1:F) else 0) *
      probe F (Heads.expansion F 2 x) q) = x p • probe F (frontVec F p) := by
  funext q
  rw [probe_apply, Heads.expansion, Fintype.linearCombination_apply, map_sum, mul_sum]
  rw [sum_eq_single_of_mem p (mem_univ _)]
  · rw [Pi.smul_apply, smul_eq_mul, map_smul, smul_eq_mul, probe_apply, board_coeff]
    by_cases h : p.1.val = {q.1.1,q.2.1} ∧ p.2.val = {q.1.2,q.2.2}
    · rw [pair_eq_weight _ _ h.1 h.2, ite_eq_left rfl, one_mul]
    · rw [ite_eq_right h,mul_zero,mul_zero]
  · intro p' _ hp'
    rw [map_smul, smul_eq_mul, board_coeff]
    by_cases h : p'.1.val = {q.1.1,q.2.1} ∧ p'.2.val = {q.1.2,q.2.2}
    · rw [pair_eq_weight _ _ h.1 h.2, ite_eq_right ((Heads.weight_injective 2).ne hp'), zero_mul]
    · rw [ite_eq_right h, mul_zero, mul_zero]

end Quad

namespace SlowParameter
open Quad

variable {O : ValuationSubring F} (p : SlowParameter O (residue O) K)
    (T : Table F 5 m) [CharZero (ResidueField p.ring)] (I : Finset (Fin m))

/-- Every pivot rectangle is present individually on this very same arc.
No additional degeneration or replacement of the batch is made. -/
theorem hit_rectangles :
    ∀ b ∈ Heads.family (batch (p.twist weightsR weightsC T) p.ring 2 I) 2,
      frontVec (ResidueField p.ring) b ∈ batch (p.twist weightsR weightsC T) p.ring 2 I := by
  intro b hb
  let k := ResidueField p.ring
  let E := batch (p.twist weightsR weightsC T) p.ring 2 I
  obtain ⟨x,hx,hb',_⟩ := (Heads.mem_pivots _ _ _).mp hb
  change Heads.expansion k 2 x ∈ E at hx
  have he := p.fixed_pair weightsR weightsC T I
    (fun j => if j = Heads.weight b then 1 else 0) hx
  have hs (c : k) (y : Query → k) : restore (c • y) = c • restore y := by
    funext i
    simp only [restore, Pi.smul_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  rw [select_board x b, hs, restore_probe_front, smul_smul] at he
  have hn : x b * 12 ≠ 0 := mul_ne_zero hb' (by norm_num)
  exact (E.smul_mem_iff hn).mp he

end SlowParameter
end PermR90P5Border.Bridge

