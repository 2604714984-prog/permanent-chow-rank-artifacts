module
public import PermExit4.Toric

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K : Type*} [Field K] {n m : ℕ}
open Function

variable {F : Coeff K n} {c : K}

def twist (x : Torus K n) : Module.End K (K × Coeff K n) where
  toFun v := (v.1,fun q => (character x q : K) * v.2 q)
  map_add' v w := by ext <;> simp [mul_add]
  map_smul' r v := by ext <;> simp [mul_left_comm]

theorem twist_mem (x : Torus K n) {v : K × Coeff K n}
    (h : v ∈ hull K (normalize F c m)) : twist x v ∈ hull K (normalize F c m) := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y,rfl⟩ := hv
    apply Submodule.subset_span
    refine ⟨x*y,?_⟩
    ext <;> simp [twist,liftPoint,normalize,char_mul]; ring
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

variable [CharZero K]

/-- An affine projector for each unwanted character, all over the base field. -/
theorem torus_mem (hs : supported F c) (hm : 0 < m) :
    ((m : K),target K n) ∈ hull K (normalize F c m) := by
  classical
  let W := hull K (normalize F c m)
  have ha (s : Finset (Index n)) : ∃ v : Coeff K n, ((m : K),v) ∈ W ∧
      (∀ q, matching q → v q = 1) ∧ ∀ q ∈ s, ¬matching q → v q = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨(m : K) • normalize F c m 1,?_,?_,by simp⟩
      · have hv : liftPoint K (normalize F c m) 1 ∈ W := Submodule.subset_span ⟨1,rfl⟩
        simpa [liftPoint] using W.smul_mem (m : K) hv
      · intro q hq
        have hc := hs.1
        have hn : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        simp only [Pi.smul_apply,smul_eq_mul,normalize,hs.2.1 _ hq,char_match _ hq, Units.val_one]
        field_simp
    | insert q s _ ih =>
      obtain ⟨v,hv,he,hz⟩ := ih
      by_cases hq : matching q
      · exact ⟨v,hv,he,by simpa [hq] using hz⟩
      obtain ⟨x,hx⟩ := char_separate (K := K) hq
      let a : K := character x q
      have hn : 1-a ≠ 0 := sub_ne_zero.mpr (fun h => hx (Units.ext h.symm))
      let v' := fun i => (1-a)⁻¹ * ((character x i : K)*v i - a*v i)
      refine ⟨v',?_,?_,?_⟩
      · have h := W.smul_mem (1-a)⁻¹ (W.sub_mem (twist_mem x hv) (W.smul_mem a hv))
        convert h using 1
        apply Prod.ext
        · change (m : K) = (1-a)⁻¹ * (m-a*m)
          rw [← one_sub_mul,inv_mul_cancel_left₀ hn]
        · rfl
      · intro i hi
        simp [v',char_match _ hi,he i hi,hn]
      · intro i hi h
        rcases mem_insert.mp hi with rfl|hi
        · simp [v',a]
        · simp [v',hz i hi h]
  obtain ⟨v,hv,he,hz⟩ := ha univ
  have eq : v = target K n := by
    funext q
    by_cases h : matching q
    · simp [target,h,he q h]
    · simp [target,h,hz q (mem_univ q) h]
  exact eq ▸ hv

def torusRing (K : Type*) [Field K] (n : ℕ) :=
  productRing (powerRing (laurent K) (Fin n)) (powerRing (laurent K) (Fin n))

omit [CharZero K] in
theorem reg_ratio (r : Route n) :
    (fun a : Scale K n => (ratio a r : K)) ∈ powerRing (laurent K) (Fin n) := by
  have h := reg_prod univ (f := fun i (a : Scale K n) => (a (r i) : K))
    (fun i _ => power_coord unit_coord (r i))
  have g := reg_prod univ (f := fun i (a : Scale K n) => (↑(a i)⁻¹ : K))
    (fun i _ => power_coord inv_coord i)
  have he (a : Scale K n) : (ratio a r : K) =
      (∏ i, (a (r i) : K)) * ∏ i, (↑(a i)⁻¹ : K) := by
    simp [ratio,div_eq_mul_inv,prod_inv_distrib]
  simp_rw [he]
  exact mul_mem h g

omit [CharZero K] in
theorem reg_normalize : Regular (torusRing K n) (normalize F c m) := by
  classical
  have h (q : Index n) : (fun x => normalize F c m x q) ∈ torusRing K n := by
    let R := powerRing (laurent K) (Fin n)
    have h1 : (fun x : Torus K n => (ratio x.1 q.1 : K)) ∈ torusRing K n :=
      ⟨fun _ => reg_ratio _,fun x => R.algebraMap_mem (ratio x q.1 : K)⟩
    have h2 : (fun x : Torus K n => (ratio x.2 q.2 : K)) ∈ torusRing K n :=
      ⟨fun y => R.algebraMap_mem (ratio y q.2 : K),fun _ => reg_ratio _⟩
    exact mul_mem ((torusRing K n).algebraMap_mem (F q / ((m : K)*c))) (mul_mem h1 h2)
  let u := fun q => (Pi.single q (1 : K) : Coeff K n)
  have he : normalize F c m = fun x => ∑ q, normalize F c m x q • u q := by
    funext x q
    simp [u,Pi.single_apply]
  rw [he]
  exact regular_sum _ (f := fun q x => normalize F c m x q • u q)
    fun q _ => Regular.smul (h q) (regular_const _)

theorem torus_domain : NoZeroDivisors (torusRing K n) := by
  have := laurent_domain (K := K)
  have := power_domain (laurent K) (Fin n)
  exact product_domain _ _

end PermExit4

