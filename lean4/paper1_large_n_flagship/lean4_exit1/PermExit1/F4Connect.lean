module

public import PermExit1.F4Edge
public import PermExit1.F4Test

set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable {L : ι → Parent K n} {n3 : 3 ≤ n} {B D : Finset ι}

def Connected (L : ι → Parent K n) (h : 1 ≤ n) (B D : Finset ι) :=
  ∀ color : ι → Bool, (∀ b ∈ B, ∀ i ∈ D, Edge L h B b i → color b = color i) →
    ∀ i ∈ D, ∀ k ∈ D, color i = color k

variable [CharZero K]

theorem block_decomp (bb : BasisBlocks L n3 B) (q : Op K n 1) :
    ∃ x : B → Op K n 1, (∀ b : B, x b ∈ IF L (others B b.val) 1 (by omega)) ∧ ∑ b, x b = q := by
  classical
  have hn : 1 ≤ n := by omega
  choose x hx using fun b : B => (block_iso bb b b.property).2 (read (L b) 1 hn q)
  refine ⟨fun b : B => (x b).val,fun b : B => (x b).property,?_⟩
  apply bb.1
  change (fun i : B => read (L i) 1 hn (∑ b, (x b).val)) = fun i : B => read (L i) 1 hn q
  funext i
  rw [map_sum,sum_eq_single i]
  · exact hx i
  · intro b _ ne
    exact (mem_if_read _ _ _ _).mp (x b).property i
      (show i.val ∈ others B b from mem_erase.mpr
        ⟨fun e => ne (Subtype.ext e.symm),i.property⟩)
  · simp

theorem split_cells (bb : BasisBlocks L n3 B) (_sub : B ⊆ D) (color : ι → Bool)
    (hc : ∀ b ∈ B, ∀ i ∈ D, Edge L (by omega) B b i → color b = color i) (g : Cell n) :
    ∃ q : Op K n 1, ∀ i ∈ D, act q.val (term (L i)).val =
      (if color i then (1 : K) else 0) • act (X g) (term (L i)).val := by
  obtain ⟨x,hx,he⟩ := block_decomp bb (cellOp K g)
  let d := fun i => if color i then (1 : K) else 0
  refine ⟨∑ b : B, d b • x b,fun i hi => ?_⟩
  have hm (b : B) : d b • act (x b).val (term (L i)).val =
      d i • act (x b).val (term (L i)).val := by
    by_cases h : color b = color i
    · simp [d,h]
    have hz : read (L i) 1 (by omega) (x b) = 0 :=
      by_contra fun hn => h (hc b b.property i hi ⟨⟨_,hx b⟩,hn⟩)
    rw [← mem_ker,read_ker,mem_Ann] at hz
    rw [hz,smul_zero,smul_zero]
  change _ = d i • act (cellOp K g).val _
  rw [← he]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,hm,smul_sum]

theorem no_split (full : Full L n3 D) (bb : BasisBlocks L n3 B) (sub : B ⊆ D)
    (inc : Pspace K n 2 (by omega) ≤ Z L D 2 (by omega)) :
    Connected L (by omega) B D := by
  intro c hc
  choose A hA using split_cells bb sub c hc
  have hn : 2 ≤ n := by omega
  have eq (g l) : act ((A g).val * X l) (target K n).val =
      act ((A l).val * X g) (target K n).val := by
    let Q := mulOp (A g) (cellOp K l) - mulOp (A l) (cellOp K g)
    have he (F : Poly K n) : act Q.val F = 0 ↔ act ((A g).val * X l) F =
        act ((A l).val * X g) F := by
      unfold Q
      rw [Submodule.coe_sub,map_sub,LinearMap.sub_apply,sub_eq_zero]
      rfl
    apply (he _).mp
    apply (mem_Ann _ hn Q).mp
    apply (polar_inc L D 2 hn).mp inc
    rw [mem_IF]
    intro i hi
    rw [he,mul_comm,mul_comm (A l).val,act_mul,act_mul,hA _ i hi,hA _ i hi,
      map_smul,map_smul,← act_mul,← act_mul,mul_comm (X l)]
  obtain ⟨r,hr⟩ := cell_center n3 A eq
  have scalar (i) (hi : i ∈ D) : r = if c i then (1 : K) else 0 := by
    by_contra ne
    have hzero (g) : act (X g) (term (L i)).val = 0 := by
      have h := hA g i hi
      rw [hr,map_smul,LinearMap.smul_apply] at h
      by_contra hn'
      exact ne (smul_left_injective K hn' h)
    have h := euler (term (L i))
    simp only [← act_X,hzero,mul_zero,sum_const_zero] at h
    have hz := (smul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    exact (nonzeroProduct _).mpr (full i hi).1.ne_zero (Subtype.ext hz)
  intro i hi k hk
  have he := (scalar i hi).symm.trans (scalar k hk)
  cases e : c i <;> cases f : c k <;> simp_all only [Bool.false_eq_true,
    ↓reduceIte,zero_ne_one,one_ne_zero]

omit [CharZero K] in
theorem propagate (conn : Connected L (by omega) B D) (edge : SameOnEdges L (by omega) B D) :
    Same L n3 D := by
  classical
  intro i hi k hk q hq
  let c := fun i => decide (act q.val (term (L i)).val = 0)
  have hc (b) (hb : b ∈ B) (i) (hi : i ∈ D) (he : Edge L (by omega) B b i) :
      c b = c i := by simp [c,edge b hb i hi he q hq]
  simpa [c] using conn c hc i hi k hk

end PermExit1.F4_0
