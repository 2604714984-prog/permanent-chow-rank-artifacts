module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section
noncomputable section
namespace PermP4Grassmann

open Module LinearMap Matrix Finset

variable {E : Type*} [Field E] (O : ValuationSubring E)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
A chart of the Grassmannian in a valuation ring. The nonzero columns are
indexed by a set of pivots, on which the matrix restricts to the identity.
The same chart therefore works on both fibres. The complementary projection
realizes the quotient in the fixed ambient coordinate space.
-/

/-- A set of coordinate pivots and the corresponding integral echelon matrix.
Zero columns are retained to allow direct composition with ambient maps. -/
def Echelon {R : Type*} [CommRing R] (S : Finset ι) (B : Matrix ι ι R) : Prop :=
  (∀ i ∈ S, ∀ j, B i j = if i = j then 1 else 0) ∧
  (∀ j ∉ S, ∀ i, B i j = 0)

section Chart

variable {R F : Type*} [CommRing R] [Field F] {S : Finset ι}

omit [Fintype ι] in
theorem Echelon.map {B : Matrix ι ι R} (h : Echelon S B) (f : R →+* F) :
    Echelon S (B.map f) := by
  constructor
  · intro i hi j
    simp only [Matrix.map_apply, h.1 i hi, apply_ite f, map_one, map_zero]
  · intro j hj i
    rw [Matrix.map_apply, h.2 j hj, map_zero]

/-- Pivot columns stay independent and span the image. -/
theorem Echelon.rank {B : Matrix ι ι F} (h : Echelon S B) :
    B.rank = S.card := by
  apply le_antisymm
  · rw [← Matrix.rank_transpose]
    apply Matrix.rank_le_card_of_support_subset
    intro j hj
    by_contra hj'
    exact hj (funext fun i => h.2 j hj' i)
  · have H : B.submatrix (fun i : S => i.val) (fun j : S => j.val) = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, h.1 _ i.property, Matrix.one_apply, Subtype.val_inj]
    have L := B.rank_submatrix_le (fun i : S => i.val) (fun j : S => j.val)
    rwa [H, Matrix.rank_one, Fintype.card_coe] at L

theorem Echelon.idempotent {B : Matrix ι ι R} (h : Echelon S B) :
    B * B = B := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single j]
  · by_cases hj : j ∈ S
    · simp [h.1 j hj]
    · simp [h.2 j hj]
  · intro k hkj
    by_cases hk : k ∈ S
    · simp [h.1 k hk, hkj]
    · simp [h.2 k hk]

theorem Echelon.ker_complement {B : Matrix ι ι F} (h : Echelon S B) :
    ker (1 - B).mulVecLin = LinearMap.range B.mulVecLin := by
  ext x
  rw [mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_eq_zero]
  constructor
  · intro hx
    exact ⟨x, hx.symm⟩
  · rintro ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h.idempotent]

end Chart

omit [DecidableEq ι] in
/-- Normalize at the coordinate of maximal valuation norm. Coordinates
already zero stay zero, and all coordinates become integral. -/
theorem normalized_pivot (V : Submodule E (ι → E)) (S : Finset ι)
    (hs : S.card < finrank E V) :
    ∃ p ∉ S, ∃ w : ι → O, w p = 1 ∧ (∀ i ∈ S, w i = 0) ∧
      (fun i => O.subtype (w i)) ∈ V := by
  let f : V →ₗ[E] (S → E) :=
    { toFun := fun x i => x.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hn : ker f ≠ ⊥ := by
    intro H
    have L := LinearMap.finrank_le_finrank_of_injective (ker_eq_bot.mp H)
    rw [finrank_pi, Fintype.card_coe] at L
    exact hs.not_ge L
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hxS (i) (hi : i ∈ S) : x.val i = 0 :=
    congrFun (mem_ker.mp hx) ⟨i, hi⟩
  have hne : x.val ≠ 0 := fun H => hx0 (Subtype.ext H)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image univ (fun j => O.valuation (x.val j))
    ⟨i, mem_univ _⟩
  have hw (j : ι) : ∃ a : O, O.subtype a * x.val p = x.val j :=
    (O.valuation_le_iff _ _).mp (hp j (mem_univ _))
  choose w hw using hw
  have hp0 : x.val p ≠ 0 := by
    intro H
    exact hi (by rw [← hw i, H, mul_zero]; rfl)
  refine ⟨p, fun h => hp0 (hxS _ h), w, ?_, ?_, ?_⟩
  · apply O.subtype_injective
    apply mul_right_cancel₀ hp0
    rw [hw, map_one, one_mul]
  · intro j hj
    apply O.subtype_injective
    apply mul_right_cancel₀ hp0
    rw [hw, hxS _ hj, map_zero, zero_mul]
  · have heq : (fun j => O.subtype (w j)) = (x.val p)⁻¹ • x.val := by
      funext j
      rw [Pi.smul_apply, smul_eq_mul, ← hw j, mul_comm (O.subtype _),
        ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
    rw [heq]
    exact V.smul_mem _ x.property

/-- Successive pivoting. Choose a vector vanishing on earlier pivots, then
clear its pivot coordinate in all earlier columns by integral operations. -/
theorem echelon_columns (V : Submodule E (ι → E)) (k : ℕ) (hk : k ≤ finrank E V) :
    ∃ S : Finset ι, ∃ B : Matrix ι ι O, S.card = k ∧ Echelon S B ∧
      ∀ j, (B.map O.subtype).col j ∈ V := by
  induction k with
  | zero =>
    refine ⟨∅, 0, rfl, ⟨by simp, by simp⟩, ?_⟩
    intro j
    have hz : ((0 : Matrix ι ι O).map O.subtype).col j = 0 := by
      ext i
      simp
    rw [hz]
    exact V.zero_mem
  | succ k ih =>
    obtain ⟨S, B, hS, hB, hV⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨p, hp, w, hw, hwS, hwV⟩ :=
      normalized_pivot O V S (by rw [hS]; exact hk)
    let a : ι → O := fun j => (if p = j then 1 else 0) - B p j
    let C : Matrix ι ι O := Matrix.of fun i j => B i j + a j * w i
    refine ⟨insert p S, C, by rw [card_insert_of_notMem hp, hS], ⟨?_, ?_⟩, ?_⟩
    · intro i hi j
      rcases mem_insert.mp hi with rfl | hi
      · simp [C, a, hw]
      · simp [C, hwS _ hi, hB.1 _ hi]
    · intro j hj i
      have hnj : j ∉ S := fun h => hj (mem_insert_of_mem h)
      have hpj : p ≠ j := by rintro rfl; exact hj (mem_insert_self _ _)
      simp [C, a, hpj, hB.2 _ hnj]
    · intro j
      have heq : (C.map O.subtype).col j =
          (B.map O.subtype).col j + O.subtype (a j) • (fun i => O.subtype (w i)) := by
        funext i
        simp only [C, Matrix.col_apply, Matrix.map_apply, Matrix.of_apply, map_add, map_mul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]
      exact V.add_mem (hV j) (V.smul_mem _ hwV)

/-- A single integral echelon chart realizes the given plane over the
fraction field and a plane of equal dimension over the residue field. -/
theorem integral_echelon (V : Submodule E (ι → E)) :
    ∃ S : Finset ι, ∃ B : Matrix ι ι O, S.card = finrank E V ∧ Echelon S B ∧
      LinearMap.range (B.map O.subtype).mulVecLin = V ∧
      (B.map (IsLocalRing.residue O)).rank = finrank E V := by
  obtain ⟨S, B, hS, hB, hV⟩ := echelon_columns O V _ le_rfl
  refine ⟨S, B, hS, hB, ?_, (hB.map _).rank.trans hS⟩
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hV j
  · exact ((hB.map O.subtype).rank.trans hS).ge

omit [DecidableEq ι] in
/-- Enlarge any span to a plane of prescribed dimension within the ambient
dimension. This step also covers repeated, proportional or zero vectors. -/
theorem enlarge_plane {d : ℕ} (h : d ≤ Fintype.card ι) (v : Fin d → ι → E) :
    ∃ V : Submodule E (ι → E), finrank E V = d ∧ ∀ j, v j ∈ V := by
  let M : Matrix ι (Fin d) E := Matrix.of fun i j => v j i
  let W := LinearMap.range M.mulVecLin
  have hW : finrank E W ≤ d := M.rank_le_card_width.trans (Fintype.card_fin d).le
  have extend (k : ℕ) (hk : finrank E W + k ≤ Fintype.card ι) :
      ∃ V : Submodule E (ι → E), W ≤ V ∧ finrank E V = finrank E W + k := by
    induction k with
    | zero => exact ⟨W, le_rfl, rfl⟩
    | succ k ih =>
      obtain ⟨V, hv, hd⟩ := ih (by omega)
      have hlt : finrank E V < finrank E (ι → E) := by rw [hd, finrank_pi]; omega
      obtain ⟨x, hx⟩ := V.exists_of_finrank_lt hlt
      have hx' : x ∉ V := by simpa using hx 1 one_ne_zero
      exact ⟨V ⊔ Submodule.span E {x}, hv.trans le_sup_left,
        by rw [Submodule.finrank_sup_span_singleton hx', hd, Nat.add_assoc]⟩
  obtain ⟨V, hV, hd⟩ := extend (d - finrank E W) (by omega)
  refine ⟨V, by omega, fun j => hV ?_⟩
  exact ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩

/-- Complementary projection with integral entries, killing all specified
vectors upstairs and with exactly the prescribed nullity after reduction. -/
theorem integral_projection {d : ℕ} (h : d ≤ Fintype.card ι) (v : Fin d → ι → E) :
    ∃ A : Matrix ι ι O, (∀ j, (A.map O.subtype).mulVec (v j) = 0) ∧
      finrank (IsLocalRing.ResidueField O)
        (LinearMap.ker (A.map (IsLocalRing.residue O)).mulVecLin) = d := by
  obtain ⟨V, hd, hv⟩ := enlarge_plane h v
  obtain ⟨S, B, _, hB, hV, hres⟩ := integral_echelon O V
  refine ⟨1 - B, ?_, ?_⟩
  · intro j
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
    apply (mem_ker (f := (1 - B.map O.subtype).mulVecLin)).mp
    rw [(hB.map O.subtype).ker_complement, hV]
    exact hv j
  · rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
      (hB.map (IsLocalRing.residue O)).ker_complement]
    exact hres.trans hd

/-- Reduction cannot increase rank. Apply the integral echelon chart to the
column space, and reduce the identity expressing that its projector fixes the
matrix. No integrality of a chosen factorization of the matrix is required. -/
theorem rank_residue_le {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix ι κ O) :
    (M.map (IsLocalRing.residue O)).rank ≤ (M.map O.subtype).rank := by
  obtain ⟨S, B, _, hB, hV, hres⟩ :=
    integral_echelon O (LinearMap.range (M.map O.subtype).mulVecLin)
  have hBM : B * M = M := by
    apply Matrix.map_injective O.subtype_injective
    change (B * M).map O.subtype = M.map O.subtype
    rw [Matrix.map_mul]
    apply Matrix.mulVec_injective
    funext x
    have hm := (M.map O.subtype).mulVecLin.mem_range_self x
    rw [← hV, ← (hB.map O.subtype).ker_complement, mem_ker,
      Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero, Matrix.mulVec_mulVec] at hm
    exact hm.symm
  have hr := congrArg (fun N : Matrix ι κ O => N.map (IsLocalRing.residue O)) hBM
  change (B * M).map (IsLocalRing.residue O) = M.map (IsLocalRing.residue O) at hr
  rw [Matrix.map_mul] at hr
  exact (congrArg Matrix.rank hr.symm).le.trans
    ((Matrix.rank_mul_le_left _ _).trans hres.le)

end PermP4Grassmann
