module
public import PermExit4.Pool

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
  {m : ℕ} {P : V} {φ : Y → V}

def Reads {T : Type*} (S : Finset (Fin m)) (H : (Fin m → Y) → T) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → H x = H y

/-- The first factor absorbs the arbitrary coefficient and one residual coordinate. -/
def term (φ : Y → V) (P : V) (H : (Fin m → Y) → V →ₗ[K] K)
    (l : List (V →ₗ[K] K)) (y : Fin m → Y) :=
  H y (residual φ P y) * (l.map fun a => a (residual φ P y)).prod

/-- Finite sums of monomials. The zero polynomial is included by the empty sum. -/
def localSpace (K : Type*) [Field K] [Module K V] (φ : Y → V) (P : V)
    (m : ℕ) (nonlinear : Bool) : Submodule K ((Fin m → Y) → K) :=
  Submodule.span K {f | ∃ (S : Finset (Fin m)) (H : (Fin m → Y) → V →ₗ[K] K) (l : List (V →ₗ[K] K)),
    Reads S H ∧ S.card + l.length + 1 ≤ m ∧ (nonlinear = true ∨ l = []) ∧
      term φ P H l = f}

def NoIdentity (K : Type*) [Field K] [Module K V] (φ : Y → V) (P : V)
    (U : Set (Fin m → Y)) (n : Bool) :=
  ¬ ∃ f ∈ localSpace K φ P m n, ∀ y ∈ U, f y = 1

variable {s : Finset (Fin m → Y)} {μ : (Fin m → Y) → K}

theorem annihilate_term (h : Balanced K φ P s μ) (S : Finset (Fin m))
    (H : (Fin m → Y) → V →ₗ[K] K) (l : List (V →ₗ[K] K))
    (hr : Reads S H) (hc : S.card + l.length + 1 ≤ m) :
    ∑ y ∈ s, μ y * term φ P H l y = 0 := by
  induction l generalizing S H with
  | nil =>
    have he : ∃ i, i ∉ S := by
      by_contra! hn
      have ht : S = univ := eq_univ_of_forall hn
      simp [ht] at hc
    obtain ⟨i,hi⟩ := he
    simpa [term] using balanced_integral h i H
      (fun x y hxy => hr x y fun j hj => hxy j (by rintro rfl; contradiction))
  | cons a l ih =>
    simp only [List.length_cons] at hc
    let G := fun (v : (Fin m → Y) → V) y => a (v y) • H y
    have h1 (j : Fin m) :
        ∑ y ∈ s, μ y * term φ P (G fun z => φ (z j)) l y = 0 := by
      refine ih (insert j S) _ ?_ (by have := card_insert_le j S; omega)
      intro x y hxy
      simp only [G,hxy j (mem_insert_self _ _),hr x y fun k hk => hxy k (mem_insert_of_mem hk)]
    have h2 : ∑ y ∈ s, μ y * term φ P (G fun _ => P) l y = 0 :=
      ih S _ (fun x y hxy => by simp only [G,hr x y hxy]) (by omega)
    calc
      _ = ∑ y ∈ s, ((∑ j, μ y * term φ P (G fun z => φ (z j)) l y) -
          μ y * term φ P (G fun _ => P) l y) := by
        refine sum_congr rfl fun y _ => ?_
        simp only [term,List.map_cons,List.prod_cons,G, LinearMap.smul_apply,smul_eq_mul,
          ← mul_sum, ← sum_mul]
        rw [show a (residual φ P y) = ∑ j, a (φ (y j)) - a P by simp [residual]]
        ring
      _ = 0 := by rw [sum_sub_distrib,sum_comm,h2]; simp [h1]

theorem same_measure (h : Balanced K φ P s μ) {n : Bool} {f : (Fin m → Y) → K}
    (hf : f ∈ localSpace K φ P m n) : ∑ y ∈ s, μ y * f y = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S,H,l,hr,hc,_,rfl⟩ := hg
    exact annihilate_term h S H l hr hc
  | zero => simp
  | add f g _ _ ih ih' => simp [mul_add,sum_add_distrib,ih,ih']
  | smul a f _ ih =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (μ _) a,← mul_sum,ih,mul_zero]

theorem no_identity {U : Set (Fin m → Y)} (h : Witness K φ P U) (n : Bool) :
    NoIdentity K φ P U n := by
  obtain ⟨s,μ,hs,_,hu⟩ := h
  rintro ⟨f,hf,he⟩
  have e := same_measure hs hf
  rw [sum_congr (s₂ := s) rfl (fun y hy => by rw [he y (hu y hy), mul_one] :
    ∀ y ∈ s, μ y * f y = μ y),hs.1] at e
  exact one_ne_zero e

theorem identity_converse (hm : 0 < m) {U : Set (Fin m → Y)} (n : Bool)
    (h : NoIdentity K φ P U n) : ((m : K),P) ∈ hull K φ := by
  by_contra hn
  obtain ⟨L,hL⟩ := constant_multiplier hn
  apply h
  exact ⟨_,Submodule.subset_span ⟨∅,fun _ => L,[],fun _ _ _ => rfl, by simpa using (show 1 ≤ m from hm),
    Or.inr rfl,rfl⟩,fun y _ => by simp [term,hL]⟩

variable {R : Subalgebra K (Y → K)} [Nonempty Y] [NoZeroDivisors R]
  [CharZero K] [FiniteDimensional K (hull K φ)]

/-- Four-way equivalence on every prescribed open set. -/
theorem local_barrier (hφ : Regular R φ) (hm : 0 < m) (P : V) :
    ((m : K)⁻¹ • P ∈ affineSpan K (Set.range φ) ↔
      ∀ U : Set (Fin m → Y), Patch R U → Witness K φ P U) ∧
    ((∀ U : Set (Fin m → Y), Patch R U → Witness K φ P U) ↔
      ∀ U : Set (Fin m → Y), Patch R U → NoIdentity K φ P U false) ∧
    ((∀ U : Set (Fin m → Y), Patch R U → NoIdentity K φ P U false) ↔
      ∀ U : Set (Fin m → Y), Patch R U → NoIdentity K φ P U true) := by
  rw [affine_iff hm]
  refine ⟨⟨fun hb _ => open_witness hφ hm hb, ?_⟩,
    ⟨fun h U hu => no_identity (h U hu) false, ?_⟩, ?_⟩
  · intro h
    obtain ⟨_,_,hs,_⟩ := h _ patch_all
    exact balanced_mem hm hs
  · exact fun h U hu => open_witness hφ hm (identity_converse hm false (h U hu)) hu
  · exact ⟨fun h U hu => no_identity
        (open_witness hφ hm (identity_converse hm false (h U hu)) hu) true,
      fun h U hu => no_identity
        (open_witness hφ hm (identity_converse hm true (h U hu)) hu) false⟩

end PermExit4

