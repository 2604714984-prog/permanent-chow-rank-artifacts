module

public import PermExit1P2.RateBound

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

/-- For each residual word the last factor is tested by a linear functional
annihilating the previously excluded slots. -/
structure ColumnSystem (L : Parent K n) (H S : Finset (Fin n)) (k : ℕ)
    (V : Type u) [AddCommGroup V] [Module K V] where
  read : Finset (Fin n) → V →ₗ[K] K
  separate : ∀ v, (∀ T ⊆ S, T.card = k → read T v = 0) → v = 0
  last : ∀ v, ∀ T ⊆ S, T.card+1 = k →
    ∃ f : (Fin n × Fin n → K) →ₗ[K] K, (∀ i ∈ H, f (L i) = 0) ∧
      ∀ i ∈ S, i ∉ T → read (insert i T) v = f (L i)

namespace ColumnSystem
variable {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {H S : Finset (Fin n)} {k : ℕ}

omit [FiniteDimensional K V] in
theorem cap (C : ColumnSystem L H S k V) : (finrank K V:ℝ) ≤ S.card.choose k := by
  let f : V →ₗ[K] ({T // T ∈ S.powersetCard k} → K) :=
    LinearMap.pi fun T => C.read T.val
  have h : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro v hv
    exact C.separate v fun T ht hc => congrFun hv ⟨T,mem_powersetCard.mpr ⟨ht,hc⟩⟩
  have a := LinearMap.finrank_le_finrank_of_injective h
  rw [finrank_pi,Fintype.card_coe,card_powersetCard] at a
  exact_mod_cast a

omit [FiniteDimensional K V] in
theorem closed (C : ColumnSystem L H S k V) (i : Fin n) (hi : i ∈ S)
    (h : L i ∈ slotSpan L H) (v : V) (T : Finset (Fin n)) (ht : T ⊆ S.erase i)
    (hc : T.card+1=k) : C.read (insert i T) v = 0 := by
  obtain ⟨f,hf,he⟩ := C.last v T (subset_erase.mp ht).1 hc
  have hs : slotSpan L H ≤ LinearMap.ker f := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact LinearMap.mem_ker.mpr (hf j hj)
  rw [he i hi (subset_erase.mp ht).2]
  exact LinearMap.mem_ker.mp (hs h)

omit [FiniteDimensional K V] in
def cut (C : ColumnSystem L H S k V) (i : Fin n) : Submodule K V where
  carrier := {v | ∀ T ⊆ S.erase i, T.card+1=k → C.read (insert i T) v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw T ht hc
    rw [map_add,hv T ht hc,hw T ht hc,add_zero]
  smul_mem' := by
    intro a v hv T ht hc
    rw [map_smul,hv T ht hc,smul_zero]

omit [FiniteDimensional K V] in
def miss (C : ColumnSystem L H S k V) (i : Fin n) (hi : i ∈ S) :
    ColumnSystem L (insert i H) (S.erase i) k (C.cut i) where
  read T := (C.read T).domRestrict _
  separate v hv := by
    apply Subtype.ext
    apply C.separate
    intro T ht hc
    by_cases a : i ∈ T
    · have e := v.property (T.erase i) (erase_subset_erase i ht)
        (by rw [card_erase_add_one a,hc])
      rwa [insert_erase a] at e
    exact hv T (subset_erase.mpr ⟨ht,a⟩) hc
  last v T ht hc := by
    obtain ⟨f,hf,he⟩ := C.last v.val T (subset_erase.mp ht).1 hc
    refine ⟨f,?_,fun j hj h => he j (mem_erase.mp hj).2 h⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|a
    · rw [← he _ hi (subset_erase.mp ht).2]
      exact v.property T ht hc
    exact hf _ a

omit [FiniteDimensional K V] in
def hit (C : ColumnSystem L H S (k+1) V) (i : Fin n) (hi : i ∈ S)
    (Y : Submodule K V) (h : IsCompl (C.cut i) Y) :
    ColumnSystem L H (S.erase i) k Y where
  read T := (C.read (insert i T)).domRestrict _
  separate v hv := by
    have g : v.val ∈ C.cut i ⊓ Y :=
      ⟨fun T ht hc => hv T ht (by omega),v.property⟩
    rw [h.inf_eq_bot] at g
    exact Subtype.ext (show v.val = 0 from g)
  last v T ht hc := by
    obtain ⟨a,b⟩ := subset_erase.mp ht
    obtain ⟨f,hf,he⟩ := C.last v.val (insert i T) (insert_subset hi a)
      (by rw [card_insert_of_notMem b,hc])
    refine ⟨f,hf,?_⟩
    intro j hj h
    obtain ⟨ne,hj'⟩ := mem_erase.mp hj
    change C.read (insert i (insert j T)) v.val = _
    rw [insert_comm,he _ hj' (by simp [ne,h])]

theorem dims (C : ColumnSystem L H S k V) (i : Fin n)
    (Y : Submodule K V) (h : IsCompl (C.cut i) Y) :
    (finrank K V:ℝ) = dim Y + dim (C.cut i) := by
  have a := finrank_sup_add_finrank_inf_eq (C.cut i) Y
  rw [h.inf_eq_bot,h.sup_eq_top,finrank_top,finrank_bot,add_zero,add_comm] at a
  unfold dim
  exact_mod_cast a

omit [FiniteDimensional K V] in
theorem fullCut (C : ColumnSystem L H S k V) (i : Fin n)
    (h : ∀ v, ∀ T ⊆ S.erase i, T.card+1=k → C.read (insert i T) v = 0) :
    dim (C.cut i) = (finrank K V:ℝ) := by
  rw [show C.cut i = ⊤ from eq_top_iff.mpr fun v _ => h v,dim,finrank_top]

end ColumnSystem

variable [CharZero K] {I : P2BridgeInterface K n}

/-- F1 evaluation on a product with one variable factor, and the
complementary rank identity from the perfect top pairing. -/
structure ColumnLaws (I : P2BridgeInterface K n) (L : Parent K n) : Prop where
  eval : ∀ k, k ≤ n → ∀ y ∈ I.phi L k, ∀ T : Finset (Fin n), T.card+1 = k →
    ∃ f : (Fin n × Fin n → K) →ₗ[K] K, ∀ i, ∀ _hi : i ∉ T, ∀ h : (insert i T).card=k,
      y ⟨insert i T,h⟩ = f (L i)
  pairing : ∀ j, ∀ hj : j ≤ n, dim (I.outer L j hj)+dim (I.phi L (n-j)) = n.choose j

def ColumnLaws.system (laws : ColumnLaws I L) (k : ℕ) (hk : k ≤ n) :
    ColumnSystem L ∅ univ k (I.phi L k) where
  read T := if h : T.card=k then (LinearMap.proj (R:=K) (φ:=fun _ : Word n k => K)
    ⟨T,h⟩).domRestrict (I.phi L k) else 0
  separate v hv := by
    apply Subtype.ext
    funext w
    have a := hv w.val (subset_univ _) w.property
    rw [dite_eq_left w.property] at a
    exact a
  last v T _ hc := by
    obtain ⟨f,hf⟩ := laws.eval k hk v.val v.property T hc
    refine ⟨f,by simp,?_⟩
    intro i _ hi
    have h : (insert i T).card=k := by rw [card_insert_of_notMem hi,hc]
    rw [dite_eq_left h]
    exact hf i hi h
