module

public import PermR90P5Border.TorusLimit
public import PermR90P5Border.ValuationArc

/-! A common one-parameter row-and-column translate of the actual polynomial table.
The normalizing character is placed on the scalar of each summand. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Module LinearMap Finset Rank IsLocalRing

variable {F K : Type*} [Field F] [Field K] {n m : ℕ}

def cellWeight (a b : Fin n → ℕ) (g : Cell n) := a g.1 + b g.2

def permWeight (a b : Fin n → ℕ) := (∑ i, a i) + ∑ i, b i

theorem counts_weight (w : Cell n → ℕ) (f : Fin n → Cell n) :
    Finsupp.weight w (counts f) = ∑ j, w (f j) := by
  simp only [counts, map_sum, Finsupp.weight_single, one_smul]

theorem match_weight (a b : Fin n → ℕ) {u : Idx n} (h : Match u) :
    Finsupp.weight (cellWeight a b) u = permWeight a b := by
  obtain ⟨σ, rfl⟩ := h
  simp only [counts_weight, cellWeight, sum_add_distrib, Equiv.sum_comp σ b, permWeight]

theorem cells_separable (n : ℕ) :
    Function.Injective (cellWeight (fun i : Fin n => n*i.val) (fun j => j.val)) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ h
  change n*i.val + j.val = n*u.val + v.val at h
  have hi : i.val = u.val := by
    rcases lt_trichotomy i.val u.val with hi|hi|hi
    · have := Nat.mul_le_mul_left n hi
      rw [Nat.mul_succ] at this
      omega
    · exact hi
    · have := Nat.mul_le_mul_left n hi
      rw [Nat.mul_succ] at this
      omega
  rw [hi] at h
  exact Prod.ext (Fin.ext hi) (Fin.ext (Nat.add_left_cancel h))

def planes (T : Table F n m) (I : Finset (Fin m)) : Submodule F (Cell n → F) :=
  Submodule.span F (Set.range (fun p : ↥I × Fin n => T.L p.1.val p.2))

theorem mem_planes {T : Table F n m} {I : Finset (Fin m)} {i : Fin m} (hi : i ∈ I)
    (j : Fin n) : T.L i j ∈ planes T I := Submodule.subset_span ⟨(⟨i,hi⟩, j), rfl⟩

theorem planes_mono (T : Table F n m) {I J : Finset (Fin m)} (h : I ⊆ J) :
    planes T I ≤ planes T J := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩, rfl⟩
  exact mem_planes (h i.property) j

namespace SlowParameter

variable {O : ValuationSubring F} (p : SlowParameter O (residue O) K)
  (a b : Fin n → ℕ) (T : Table F n m)

def twist : Table K n m :=
  ⟨fun i => p.incl (T.w i) / p.t ^ permWeight a b,
   fun i j => p.scale (cellWeight a b) (T.L i j)⟩

theorem scale_term (u : Idx n) (i : Fin m) :
    (term ((p.twist a b T).L i)).val.coeff u =
      p.incl ((term (T.L i)).val.coeff u) * p.t ^ Finsupp.weight (cellWeight a b) u := by
  rw [coeff_term, coeff_term, map_sum, sum_mul]
  apply sum_congr rfl
  intro f hf
  have h : counts f = u := (mem_filter.mp hf).2
  simp only [twist, scale, prod_mul_distrib, map_prod, ← prod_pow_eq_pow_sum, ← h, counts_weight]

theorem coeff_twist (u : Idx n) :
    (tableValue (p.twist a b T)).coeff u =
      p.incl ((tableValue T).coeff u) * p.t ^ Finsupp.weight (cellWeight a b) u /
        p.t ^ permWeight a b := by
  simp only [tableValue, PermR90P5Border.eval, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
    map_sum, sum_mul, div_eq_mul_inv, map_mul, scale_term]
  apply sum_congr rfl
  intro i _
  change p.incl (T.w i) / _ * _ = _
  ring

variable {T}

/-- The residue of each coefficient after the twist is the corresponding permanent
coefficient. One does not specialize any of the individual summands here. -/
theorem twisted_entry (hT : IntegralTable T O) (u : Idx n) :
    ∃ y : p.ring, (y : K) = (tableValue (p.twist a b T)).coeff u ∧
      residue p.ring y = (target (ResidueField p.ring) n).val.coeff u := by
  classical
  have hg : (hT.Q.coeff u : F) = (tableValue T).coeff u :=
    (MvPolynomial.coeff_map O.subtype _ _).symm.trans
      (congrArg (fun v : Poly F n => v.coeff u) hT.generic)
  have hc : residue O (hT.Q.coeff u) = if Match u then 1 else 0 :=
    (MvPolynomial.coeff_map (residue O) _ _).symm.trans
      ((congrArg (fun v : Poly (ResidueField O) n => v.coeff u) hT.closed).trans
        (coeff_target _ _))
  have h : permWeight a b ≤ Finsupp.weight (cellWeight a b) u ∨ residue O (hT.Q.coeff u) = 0 := by
    by_cases hm : Match u
    · exact Or.inl (match_weight a b hm).ge
    · exact Or.inr (hc.trans (ite_eq_right hm))
  obtain ⟨y, hy, hr⟩ := p.ratio _ _ _ h
  refine ⟨y, ?_, ?_⟩
  · rw [hy, hg, coeff_twist]
  · rw [hr, hc, coeff_target]
    by_cases hm : Match u
    · simp [hm, match_weight a b hm]
    · simp [hm]

theorem integral_twist (hT : IntegralTable T O) :
    Nonempty (IntegralTable (p.twist a b T) p.ring) := by
  choose y hy hr using p.twisted_entry a b hT
  obtain ⟨Q, hQ⟩ := integral_poly p.ring (tableValue (p.twist a b T))
    (fun u => hy u ▸ (y u).property)
  refine ⟨Q, hQ, ?_⟩
  apply MvPolynomial.ext
  intro u
  have he : Q.coeff u = y u := by
    apply Subtype.ext
    exact (MvPolynomial.coeff_map p.ring.subtype _ _).symm.trans
      ((congrArg (fun v : Poly K n => v.coeff u) hQ).trans (hy u).symm)
  rw [MvPolynomial.coeff_map, he, hr]

variable {α ι : Type*}

theorem move_span (w : α → ℕ) (v : ι → α → F) :
    p.move w (Submodule.span F (Set.range v)) =
      Submodule.span K (Set.range (fun i => p.scale w (v i))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Submodule.span F (Set.range v) at hx
    let G := Submodule.span K (Set.range (fun i => p.scale w (v i)))
    change p.scale w x ∈ G
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero =>
      rw [show p.scale w 0 = 0 from by ext; simp [scale]]
      exact G.zero_mem
    | add x y _ _ hx hy =>
      rw [show p.scale w (x+y) = p.scale w x + p.scale w y from by ext; simp [scale,add_mul]]
      exact G.add_mem hx hy
    | smul c x _ hx =>
      rw [show p.scale w (c • x) = p.incl c • p.scale w x from by ext; simp [scale,mul_assoc]]
      exact G.smul_mem _ hx
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact p.mem_move w (Submodule.subset_span ⟨i,rfl⟩)

variable (T)

theorem planes_twist (I : Finset (Fin m)) :
    planes (p.twist a b T) I = p.move (cellWeight a b) (planes T I) :=
  (p.move_span (cellWeight a b) (fun x : ↥I × Fin n => T.L x.1.val x.2)).symm

theorem plane_coordinates (hw : Function.Injective (cellWeight a b)) (I : Finset (Fin m)) :
    ∃ s : Finset (Cell n), s.card = finrank F (planes T I) ∧
      ∀ x, x ∈ special p.ring (residue p.ring) residue_surjective
        (planes (p.twist a b T) I) ↔ ∀ i, i ∉ s → x i = 0 := by
  rw [p.planes_twist]
  exact p.coordinate_limit residue_surjective hw (planes T I)

end SlowParameter
end PermR90P5Border.Bridge

