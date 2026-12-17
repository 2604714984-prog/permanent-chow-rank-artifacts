module
public import PermPaper4Barriers.SlotMoment

noncomputable section
open Finset MvPolynomial Module
open scoped Classical
namespace PermPaper4Barriers.Slot
open Grad
@[expose] public section

variable {K I σ ι : Type} [Field K] {n : ℕ}

theorem extra (k : Fin n) (r : I) {t : Finset (Fin n)} (hk : k ∈ t)
    {f : Input n I K → K} (hf : f ∈ tests (t.erase k)) :
    (fun z => z (k,r) * f z) ∈ tests t := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,rfl⟩ := hf
    apply Submodule.subset_span
    refine ⟨Function.update g k r,?_⟩
    funext z
    rw [simple,← mul_prod_erase _ _ hk, Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  | zero => simp; exact (tests t).zero_mem
  | add f g _ _ h k => simpa only [Pi.add_apply, mul_add] using! (tests t).add_mem h k
  | smul c f _ h =>
    simpa only [Pi.smul_apply,smul_eq_mul,mul_left_comm] using! (tests t).smul_mem c h

variable [DecidableEq ι]

def unpack (u : ι → Input n I K) (p : ι × Fin n) (r : I) := u p.1 (p.2,r)

def piece (Q : MvPolynomial ((ι × Fin n) × I) K) (a : (ι × Fin n) →₀ ℕ)
    (u : ι → Input n I K) := (expand (unpack u) Q).coeff a

theorem part [Nonempty I] (Q : MvPolynomial ((ι × Fin n) × I) K)
    (a : (ι × Fin n) →₀ ℕ) (u : ι → Input n I K) (i : ι) (t : Finset (Fin n))
    (ha : ∀ k, a (i,k) = if k ∈ t then 1 else 0) :
    (fun z => piece Q a (Function.update u i z)) ∈ tests t := by
  induction Q using MvPolynomial.induction_on generalizing a t with
  | C c =>
    by_cases he : 0 = a
    · subst a
      have ht : t = ∅ := eq_empty_iff_forall_notMem.mpr (fun k h => by simpa [h] using ha k)
      subst t
      let r : Fin n → I := fun _ => Classical.arbitrary I
      have hs : simple ∅ r ∈ (tests (K := K) ∅) := Submodule.subset_span ⟨r,rfl⟩
      have hr : c • simple ∅ r = (fun _ : Input n I K => c) := by ext; simp [simple]
      simp [piece,expand,algebraMap_eq]
      rw [← hr]; exact (tests ∅).smul_mem c hs
    simp [piece,expand,algebraMap_eq,coeff_C,he]; exact (tests t).zero_mem
  | add p q hp hq =>
    simpa [piece] using! (tests t).add_mem (hp a t ha) (hq a t ha)
  | mul_X p j hp =>
    let b := a - Finsupp.single j.1 1
    have eh (x : ι → Input n I K) : piece (p * X j) a x =
        if j.1 ∈ a.support then unpack x j.1 j.2 * piece p b x else 0 := by
      rw [piece,map_mul, show expand (unpack x) (X j) =
        C (unpack x j.1 j.2) * X j.1 by simp [expand],← mul_assoc,coeff_mul_X',
        mul_comm _ (C _),coeff_C_mul]; rfl
    simp only [eh]
    by_cases hj : j.1 ∈ a.support
    · simp only [ite_eq_left hj]
      obtain ⟨⟨s,k⟩,r⟩ := j
      by_cases hs : s = i
      · subst s
        have hk : k ∈ t := by simpa [Finsupp.mem_support_iff,ha] using hj
        have hb : ∀ l, b (i,l) = if l ∈ t.erase k then 1 else 0 := by
          intro l
          by_cases hl : l = k <;> simp [b,ha,hl,hk]
        simpa [unpack] using extra k r hk (hp b _ hb)
      have hb : ∀ l, b (i,l) = if l ∈ t then 1 else 0 := by
        intro l
        simp [b,ha,hs]
      simpa [unpack,hs] using! (tests t).smul_mem (u s (k,r)) (hp b t hb)
    simp [hj]; exact (tests t).zero_mem

abbrev Inputs (ι : Type) (n : ℕ) (I K : Type) := ι → Input n I K

variable [Fintype I] [Fintype σ] [CharZero K]
  (e : LinearMap.range (gradient I K n) ≃ₗ[K] (σ → K))

theorem many (hn : 2 ≤ n) (P : σ → K) (s : Finset ι) :
    ∃ E : Dual K (Inputs ι n I K → K), E 1 = 1 ∧
    ∀ i ∈ s, ∀ (j : σ) (t : Finset (Fin n)), t = ∅ ∨ t = univ →
    ∀ (f : Inputs ι n I K → K), (∀ u, (fun z => f (Function.update u i z)) ∈ tests t) →
    E (fun u => node e (u i) j * f u) = P j * E f := by
  obtain ⟨A,hA,w,x,hw,hx⟩ := moment e hn P
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearMap.proj 0,rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨E,hE,h⟩ := ih
    let V (a : A) : (Inputs ι n I K → K) →ₗ[K] (Inputs ι n I K → K) :=
      LinearMap.pi fun u => LinearMap.proj (Function.update u i (x a))
    let D := ∑ a, w a • V a
    have hd (f : Inputs ι n I K → K) (u : Inputs ι n I K) :
        D f u = ∑ a, w a * f (Function.update u i (x a)) := by
      simp [D,V,LinearMap.sum_apply]
    refine ⟨E.comp D,?_,?_⟩
    · have h1 : D 1 = 1 := by ext u; simp [hd,hw]
      rw [LinearMap.comp_apply,h1,hE]
    intro k hk j t ht f hf
    rcases mem_insert.mp hk with rfl|hk
    · have hd' : D (fun u => node e (u k) j * f u) = P j • D f := by
        funext u
        rw [hd,Pi.smul_apply,smul_eq_mul,hd]
        simpa using hx j t ht (fun z => f (Function.update u k z)) (hf u)
      rw [LinearMap.comp_apply,hd',map_smul,smul_eq_mul,LinearMap.comp_apply]
    have hki : k ≠ i := fun h => hi (h ▸ hk)
    have hm (u : Inputs ι n I K) : (fun z => D f (Function.update u k z)) ∈ tests t := by
      have he : (fun z => D f (Function.update u k z)) =
          ∑ a, w a • fun z => f (Function.update (Function.update u i (x a)) k z) := by
        funext z
        simp only [hd,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        exact sum_congr rfl fun a _ => by rw [Function.update_comm hki]
      rw [he]
      exact Submodule.sum_mem _ (fun a _ => (tests t).smul_mem _ (hf _))
    have hv : D (fun u => node e (u k) j * f u) = fun u => node e (u k) j * D f u := by
      funext u
      simp [hd,hki,mul_sum,mul_left_comm]
    rw [LinearMap.comp_apply,hv,h k hk j t ht _ hm,LinearMap.comp_apply]

end
end PermPaper4Barriers.Slot
