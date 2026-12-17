module
public import PermAllN.AppendixD

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

section Cokernel
variable {K I W V : Type*} [Field K] [Fintype I]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The parity-space inequality for a stable subspace with an injective
coordinate realization. Surjectivity onto any component is unnecessary. -/
theorem stable_nullity (M : Module.End K W) (A : I → Module.End K V)
    (j : W →ₗ[K] (I → V)) (hj : Function.Injective j)
    (stable : ∀ x i, j (M x) i = A i (j x i)) :
    finrank K (W ⧸ LinearMap.range M) = finrank K (ker M) ∧
    finrank K (ker M) ≤ ∑ i, finrank K (ker (A i)) := by
  constructor
  · have h₁ := (LinearMap.range M).finrank_quotient_add_finrank
    have h₂ := M.finrank_range_add_finrank_ker
    omega
  · let f : ker M →ₗ[K] (∀ i, ker (A i)) := LinearMap.pi fun i =>
      (((LinearMap.proj i).comp j).domRestrict (ker M)).codRestrict (ker (A i)) (by
        intro x
        change A i (j x.val i) = 0
        rw [← stable,show M x.val = 0 from x.property,map_zero]; rfl)
    have hi : Function.Injective f := by
      intro x y h
      exact Subtype.ext (hj (funext fun i => congrArg Subtype.val (congrFun h i)))
    simpa only [Module.finrank_pi_fintype] using finrank_le_finrank_of_injective hi

end Cokernel

variable {K : Type*} [Field K] {n : ℕ} {q : Sq K (Fin n)}

theorem layer_nullity (g : Good q) (hq : ∀ S : Block.SetN n, S.card ≠ 2 → q S = 0) (k : ℕ) :
    finrank K (ker (stepMap q k)) = n.choose k - n.choose (k+2) ∧
    (2*k+2 ≤ n → n.choose k ≤ n.choose (k+2)) ∧
    (n ≤ 2*k+2 → n.choose (k+2) ≤ n.choose k) := by
  have he := (stepMap q k).finrank_range_add_finrank_ker
  have hh := (LinearMap.range (stepMap q k)).finrank_le
  rw [layer_finrank] at he hh
  have hu (h : 2*k+2 ≤ n) : finrank K (ker (stepMap q k)) = 0 := by
    rw [ker_eq_bot.mpr (g.inj hq k h),finrank_bot]
  have hd (h : n ≤ 2*k+2) : rk (stepMap q k) = n.choose (k+2) := by
    rw [rk,range_eq_top.mpr (g.surj hq k h),finrank_top,layer_finrank]
  unfold rk at hd
  constructor
  · rcases le_total (2*k+2) n with h|h
    · have := hu h
      omega
    · have := hd h
      omega
  · exact ⟨fun h => by have := hu h; omega,fun h => by have := hd h; omega⟩

theorem parity_nullity (g : Good q) (hq : ∀ S : Block.SetN n, S.card ≠ 2 → q S = 0)
    (e : ℕ) :
    (∑ i ∈ Finset.range (n+2), finrank K (ker (stepMap q (e+2*i)))) = peak n e := by
  let c := fun i => n.choose (e+2*i)
  let d := fun i => finrank K (ker (stepMap q (e+2*i)))
  have h (i) : d i = c i - c (i+1) ∧
      (2*(e+2*i)+2 ≤ n → c i ≤ c (i+1)) ∧ (n ≤ 2*(e+2*i)+2 → c (i+1) ≤ c i) := by
    unfold d c
    rw [show e+2*(i+1) = e+2*i+2 by omega]
    exact layer_nullity g hq _
  have aux (j) : (∑ i ∈ Finset.range j, d i) + c j = (Finset.range (j+1)).sup c := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,
        (show Finset.range (j+1+1) = insert (j+1) (Finset.range (j+1)) from range_add_one),
        sup_insert,← ih,show ∀ a b : ℕ, a ⊔ b = max a b from fun _ _ => rfl]
      obtain ⟨hd,hu,hl⟩ := h j
      by_cases hle : 2*(e+2*j)+2 ≤ n
      · have := hu hle
        have hz : ∑ i ∈ Finset.range j, d i = 0 := by
          refine sum_eq_zero fun i hi => ?_
          have := mem_range.mp hi
          exact (h i).1.trans (Nat.sub_eq_zero_of_le ((h i).2.1 (by omega)))
        omega
      · have := hl (by omega)
        omega
  have he : c (n+2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  change (∑ i ∈ Finset.range (n+2), d i) = (Finset.range (n+2)).sup c
  rw [sum_range_succ,(h (n+1)).1,he,Nat.sub_zero]
  exact aux (n+1)

end PermAllN
