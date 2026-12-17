module
public import PermAllN.Essential
public import Mathlib.Data.Sym.Card

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

namespace Six
variable {K : Type*} [Field K] {n : ℕ}

def B (P : Parent K n) (S : Finset (Fin n)) (d : ℕ) : Submodule K (Poly K n) :=
  Submodule.span K (Set.range fun T : {T : Finset (Fin n) // T ⊆ S ∧ T.card = d} =>
    (subprod P T.val).val)

instance finiteB (P : Parent K n) (S : Finset (Fin n)) (d : ℕ) :
    FiniteDimensional K (B P S d) := by
  unfold B
  exact Module.Finite.span_of_finite K (Set.finite_range _)

theorem memB (P : Parent K n) {S T : Finset (Fin n)} {d : ℕ}
    (ht : T ⊆ S) (hd : T.card = d) : (subprod P T).val ∈ B P S d :=
  Submodule.subset_span ⟨⟨T,ht,hd⟩,rfl⟩

def word {r d : ℕ} (z : Fin r → Poly K n) (a : Sym (Fin r) d) : Poly K n :=
  ((a : Multiset (Fin r)).map z).prod

theorem word_span {r : ℕ} (z : Fin r → Poly K n) (P : Parent K n) (S : Finset (Fin n))
    (hz : ∀ i ∈ S, ∃ c : Fin r → K, (linear K n (P i)).val = ∑ j, c j • z j)
    (T : Finset (Fin n)) (ht : T ⊆ S) :
    (subprod P T).val ∈ Submodule.span K (Set.range (word (d := T.card) z)) := by
  induction T using Finset.induction_on with
  | empty =>
    apply Submodule.subset_span
    exact ⟨Sym.nil, by simp [word,subprod]⟩
  | @insert i T hi ih =>
    obtain ⟨c,hc⟩ := hz i (ht (mem_insert_self ..))
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
      (ih ((subset_insert ..).trans ht))
    have he : (subprod P (insert i T)).val =
        (linear K n (P i)).val * (subprod P T).val := prod_insert hi
    rw [he,card_insert_of_notMem hi,hc,← hu,sum_mul]
    apply Submodule.sum_mem
    intro j _
    rw [smul_mul_assoc,mul_sum]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro a _
    rw [mul_smul_comm]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨Sym.cons j a, by simp [word,Sym.coe_cons]⟩

theorem power_bound (P : Parent K n) (S : Finset (Fin n)) (d : ℕ) :
    finrank K (B P S d) ≤ (finrank K (space P S) + d - 1).choose d := by
  let r := finrank K (space P S)
  let b := finBasis K (space P S)
  let z : Fin r → Poly K n := fun j => (linear K n (b j).val).val
  have hz (i) (hi : i ∈ S) : ∃ c : Fin r → K, (linear K n (P i)).val = ∑ j, c j • z j := by
    let x : space P S := ⟨P i,slot_mem P hi⟩
    refine ⟨fun j => b.repr x j,?_⟩
    have he := congrArg (fun y : space P S => (linear K n y.val).val) (b.sum_repr x)
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul] using he.symm
  have hs : B P S d ≤ Submodule.span K (Set.range (word (d := d) z)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨T,ht,hc⟩,rfl⟩
    subst d
    exact word_span z P S hz T ht
  let _ : Module.Finite K (Submodule.span K (Set.range (word (d := d) z))) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  have := (Submodule.finrank_mono hs).trans (finrank_range_le_card _)
  simpa only [Sym.card_sym_eq_choose,Fintype.card_fin,r] using this

theorem erase_bound (P : Parent K n) (S : Finset (Fin n)) (d : ℕ) (i : Fin n) :
    finrank K (B P S (d+1)) ≤ finrank K (B P (S.erase i) (d+1)) +
      finrank K (B P (S.erase i) d) := by
  let f := LinearMap.mulLeft K (linear K n (P i)).val
  let U := B P (S.erase i) (d+1)
  let V := B P (S.erase i) d
  have h : B P S (d+1) ≤ U ⊔ V.map f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨T,ht,hc⟩,rfl⟩
    by_cases hi : i ∈ T
    · apply Submodule.mem_sup_right
      refine ⟨(subprod P (T.erase i)).val,memB _ (erase_subset_erase i ht)
        (by have := card_erase_add_one hi; omega),?_⟩
      exact mul_prod_erase T (fun t => (linear K n (P t)).val) hi
    apply Submodule.mem_sup_left
    exact memB _ (subset_erase.mpr ⟨ht,hi⟩) hc
  have ht := Submodule.finrank_mono h
  have hh := Submodule.finrank_sup_add_finrank_inf_eq U (V.map f)
  have hh' := Submodule.finrank_map_le f V
  exact ht.trans ((Nat.le.intro hh).trans (Nat.add_le_add_left hh' _))

end Six
end PermAllN
