module

public import PermExit1P1.Johnson

@[expose] public section

open Finset Matrix Module
noncomputable section
namespace Perm86.P1


variable {N k s r : ℕ}

def prevChoose (N k : ℕ) := if k = 0 then 0 else N.choose (k-1)

def through (N s k : ℕ) := ⨆ i ≤ k, block N s i

theorem blockRank (hk : k ≤ s) (hs : k+s ≤ N) :
    finrank ℝ (block N s k) = finrank ℝ (harmonic N k) := by
  rw [block, ← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  change inc N k s *ᵥ x.val = 0 at hx
  have h := inclusionGram hk hs x.property
  rw [hx, zero_dotProduct] at h
  have hp : (0:ℝ) < (N-2*k).choose (s-k) := by
    exact_mod_cast Nat.choose_pos (show s-k ≤ N-2*k by omega)
  exact Subtype.ext (dotProduct_self_eq_zero.mp
    ((mul_eq_zero.mp h.symm).resolve_left hp.ne'))

theorem blockLower (hk : k ≤ s) (hs : k+s ≤ N) :
    N.choose k ≤ finrank ℝ (block N s k) + prevChoose N k := by
  rw [blockRank hk hs]
  cases k with
  | zero =>
    rw [harmonic, ite_eq_left rfl, finrank_top, finrank_pi, sliceCard]
    exact Nat.le_add_right _ _
  | succ k =>
    let d := (inc N k (k+1))ᵀ.mulVecLin
    have e := d.finrank_range_add_finrank_ker
    have h := d.range.finrank_le
    rw [finrank_pi, sliceCard] at e h
    simp only [harmonic, prevChoose, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    change N.choose (k+1) ≤ finrank ℝ d.ker + N.choose k
    omega

theorem throughUpper (hk : k ≤ s) :
    finrank ℝ (through N s k) ≤ N.choose k := by
  have sub : through N s k ≤ LinearMap.range (inc N k s).mulVecLin := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    rintro _ ⟨x,_,rfl⟩
    have hp : (0:ℝ) < (s-i).choose (k-i) := by
      exact_mod_cast Nat.choose_pos (show k-i ≤ s-i by omega)
    apply (Submodule.smul_mem_iff _ hp.ne').mp
    exact ⟨inc N i k *ᵥ x, by
      rw [mulVecLin_apply, mulVec_mulVec, incChain hi, smul_mulVec, mulVecLin_apply]⟩
  refine (Submodule.finrank_mono sub).trans ?_
  simpa only [finrank_pi, sliceCard] using (inc N k s).mulVecLin.finrank_range_le

theorem eigenStrict (hr : r < k) (hk : k ≤ s) (hs : k+s ≤ N) :
    eigen N r < eigen N k := by
  have h1 : (r:ℝ) < k := by exact_mod_cast hr
  have h2 : (k:ℝ)+k ≤ N := by exact_mod_cast (show k+k ≤ N by omega)
  unfold eigen
  nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < (N:ℝ)+1-r-k by linarith)]

theorem orthogonalBlocks (hr : r < k) (hk : k ≤ s) (hs : k+s ≤ N)
    {x y : ArrayAt N s} (hx : x ∈ block N s r) (hy : y ∈ block N s k) :
    x ⬝ᵥ y = 0 := by
  have e := dotProduct_mulVec x (laplacian N s) y
  have sym : (laplacian N s)ᵀ = laplacian N s := by
    simp [laplacian, transpose_mul]
  rw [← mulVec_transpose, sym, blockEigen hk hs hy,
    blockEigen (hr.le.trans hk) (by omega) hx, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul] at e
  exact (mul_eq_zero.mp (show (eigen N k - eigen N r) * (x ⬝ᵥ y) = 0 by
    rw [sub_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr (eigenStrict hr hk hs).ne')

theorem throughSucc (N s k : ℕ) :
    through N s (k+1) = through N s k ⊔ block N s (k+1) := by
  unfold through
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    rcases Nat.eq_or_lt_of_le hi with rfl|h
    · exact le_sup_right
    exact le_sup_of_le_left (le_iSup₂ (f := fun i (_ : i ≤ k) => block N s i) i
      (Nat.le_of_lt_succ h))
  · have sub (i) (h : i ≤ k+1) := le_iSup₂
      (f := fun j (_ : j ≤ k+1) => block N s j) i h
    exact sup_le (iSup_le fun i => iSup_le fun hi => sub i (Nat.le_succ_of_le hi))
      (sub (k+1) le_rfl)

theorem throughRank (hk : k ≤ s) (hs : k+s ≤ N) :
    finrank ℝ (through N s k) = N.choose k ∧
      finrank ℝ (block N s k) + prevChoose N k = N.choose k := by
  have hi := throughUpper (N := N) hk
  have lo := blockLower hk hs
  induction k with
  | zero =>
    have e : through N s 0 = block N s 0 := by
      unfold through
      exact le_antisymm (iSup_le fun i => iSup_le fun hi =>
        by rw [Nat.eq_zero_of_le_zero hi]) (le_iSup₂
          (f := fun j (_ : j ≤ 0) => block N s j) 0 le_rfl)
    rw [e] at hi ⊢
    simp only [prevChoose, ↓reduceIte, add_zero] at lo ⊢
    exact ⟨le_antisymm hi lo,le_antisymm hi lo⟩
  | succ k ih =>
    have dis : Disjoint (through N s k) (block N s (k+1)) := by
      refine Submodule.disjoint_def.mpr fun x hx hy => dotProduct_self_eq_zero.mp ?_
      let Z : Submodule ℝ (ArrayAt N s) :=
        { carrier := {z | z ⬝ᵥ x = 0}
          add_mem' := fun {a b} ha hb => by
            change a ⬝ᵥ x = 0 at ha
            change b ⬝ᵥ x = 0 at hb
            simp [add_dotProduct,ha,hb]
          zero_mem' := zero_dotProduct _
          smul_mem' := fun t a ha => by
            change a ⬝ᵥ x = 0 at ha
            simp [smul_dotProduct,ha] }
      have sub : through N s k ≤ Z := iSup_le fun i => iSup_le fun h =>
        fun _ hz => orthogonalBlocks (Nat.lt_succ_of_le h) hk hs hz hy
      exact sub hx
    have e := Submodule.finrank_sup_add_finrank_inf_eq (through N s k) (block N s (k+1))
    rw [dis.eq_bot, finrank_bot, add_zero, ← throughSucc] at e
    have h1 : k ≤ s := by omega
    have h2 : k+s ≤ N := by omega
    have h3 := (ih h1 h2 (throughUpper h1) (blockLower h1 h2)).1
    simp [prevChoose] at lo ⊢
    omega

theorem johnsonEntry (h : s < N) (A B : Slice N s) :
    laplacian N s A B =
      if A = B then (s:ℝ)*((N:ℝ)-s)
      else if (A.val ∪ B.val).card = s+1 then -1 else 0 := by
  rw [laplacian, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    commonUpper h]
  by_cases he : A = B
  · subst B
    rw [ite_eq_left rfl, ite_eq_left rfl, union_idempotent, A.property,
      show N-(s+1) = N-s-1 by omega, Nat.choose_symm (by omega : 1 ≤ N-s),
      Nat.choose_one_right, Nat.cast_sub h.le]
    ring
  rw [ite_eq_right he, ite_eq_right he, mul_zero, zero_sub]
  split_ifs with hu
  · rw [hu, Nat.choose_self, Nat.cast_one]
  have hu' : s < (A.val ∪ B.val).card := by
    by_contra! hh
    have e1 := eq_of_subset_of_card_le (subset_union_left (s₁ := A.val) (s₂ := B.val))
      (by rw [A.property]; exact hh)
    have e2 := eq_of_subset_of_card_le (subset_union_right (s₁ := A.val) (s₂ := B.val))
      (by rw [B.property]; exact hh)
    exact he (Subtype.ext (e1.trans e2.symm))
  have hN := card_le_univ (A.val ∪ B.val)
  rw [Fintype.card_fin] at hN
  rw [Nat.choose_eq_zero_of_lt (show N-(A.val ∪ B.val).card < N-(s+1) by omega)]
  simp

theorem johnsonSpectrum (hk : k ≤ s) (hs : k+s ≤ N)
    (c : ArrayAt N k) (hc : c ∈ harmonic N k) :
    through N s (min s (N-s)) = ⊤ ∧
    (∀ i j, i < j → j ≤ s → j+s ≤ N →
      ∀ x ∈ block N s i, ∀ y ∈ block N s j, x ⬝ᵥ y = 0) ∧
    (∀ x ∈ block N s k, laplacian N s *ᵥ x = (k*((N:ℝ)-k+1)) • x) ∧
    finrank ℝ (block N s k) + prevChoose N k = N.choose k ∧
    (∑ S, (inc N k s *ᵥ c) S ^ 2) / (N.choose s:ℝ) =
      (s.descFactorial k:ℝ) * (N-s).descFactorial k / N.descFactorial (2*k) *
        ∑ A, (c A)^2 := by
  refine ⟨?_,fun _ _ h h' h'' _ hx _ hy => orthogonalBlocks h h' h'' hx hy,
    fun _ hx => blockEigen hk hs hx,(throughRank hk hs).2,?_⟩
  · apply Submodule.eq_top_of_finrank_eq
    rw [(throughRank (min_le_left s (N-s)) (by omega : min s (N-s)+s ≤ N)).1,
      finrank_pi, sliceCard]
    rcases le_total s (N-s) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h, Nat.choose_symm (by omega)]
  · simp only [sq]
    change ((inc N k s *ᵥ c) ⬝ᵥ (inc N k s *ᵥ c)) / _ = _ * (c ⬝ᵥ c)
    rw [inclusionGram hk hs hc, ← fallingRatio hk hs]
    ring

end Perm86.P1
