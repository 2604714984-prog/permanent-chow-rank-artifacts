module

public import PermExit1.F3Supports

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Finset MvPolynomial

variable {K : Type*} [Field K] {n : ℕ} {L : Parent K n}

def distinctRowsCols (e : Fin 3 → Cell n) :=
  Function.Injective (Prod.fst ∘ e) ∧ Function.Injective (Prod.snd ∘ e)

/-- A rooted tree on four vertices, with one new child at every step. -/
def isForestOfThree (P : Fin 3 → Finset (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∃ r i j k, r ∈ C ∧ i ∈ C ∧ j ∈ C ∧ k ∈ C ∧
    i ∉ ({r} : Finset (Fin n)) ∧ j ∉ ({i,r} : Finset (Fin n)) ∧
    k ∉ ({j,i,r} : Finset (Fin n)) ∧
    (P 0).card = 2 ∧ (P 1).card = 2 ∧ (P 2).card = 2 ∧
    i ∈ P 0 ∧ P 0 ⊆ {i,r} ∧ j ∈ P 1 ∧ P 1 ⊆ {j,i,r} ∧ k ∈ P 2 ∧ P 2 ⊆ {k,j,i,r}

theorem distinctCells {a b c : Cell n} (ab : ¬sameAxis a b) (ac : ¬sameAxis a c)
    (bc : ¬sameAxis b c) : distinctRowsCols ![a,b,c] := by
  simp only [sameAxis,not_or] at ab ac bc
  constructor <;> intro i j h <;> fin_cases i <;> fin_cases j <;>
    simp_all [Ne.symm ab.1, Ne.symm ab.2, Ne.symm ac.1, Ne.symm ac.2, Ne.symm bc.1, Ne.symm bc.2]

theorem upperZero {a b c : Cell n} (ab : slotMap L (X (a.1,b.2)) = 0)
    (ac : slotMap L (X (a.1,c.2)) = 0) (bc : slotMap L (X (b.1,c.2)) = 0) :
    slotMap L (det3 K false (Prod.fst ∘ ![a,b,c]) (Prod.snd ∘ ![a,b,c])) =
    slotMap L (X a * X b * X c) := by
  change slotMap L ((X (a.1,b.2) * X (b.1,c.2) - X (a.1,c.2) * X b) * X (c.1,a.2) -
    (X a * X (b.1,c.2) - X (a.1,c.2) * X (b.1,a.2)) * X (c.1,b.2) +
    (X a * X b - X (a.1,b.2) * X (b.1,a.2)) * X c) = _
  simp only [map_add,map_sub,slotMap_mul,ab,ac,bc,map_zero,LinearMap.zero_apply,
    sub_zero,zero_add]

theorem childCoeff {a b c : Cell n} {i j k : Fin n}
    (ia : i ∈ supportPair L a) (jb : j ∈ supportPair L b) (kc : k ∈ supportPair L c)
    (ja : j ∉ supportPair L a) (ka : k ∉ supportPair L a) (kb : k ∉ supportPair L b) :
    slotMap L (X a * X b * X c) ≠ 0 := by
  have ij : i ≠ j := by rintro rfl;exact ja ia
  have ik : i ≠ k := by rintro rfl;exact ka ia
  have jk : j ≠ k := by rintro rfl;exact kb jb
  simp only [hit,ne_eq,not_not] at ia jb kc ja ka kb
  intro h
  have e := threeCoeff L a b c ij ik jk
  simp only [h,Pi.zero_apply,ja,ka,kb,mul_zero,zero_mul,zero_add,add_zero] at e
  exact mul_ne_zero kc (mul_ne_zero jb ia) e.symm

theorem threeEdges [CharZero K] (L : Parent K n) (_n2 : 2 ≤ n) (C : Finset (Fin n))
    (m : MinimalDependent L C) (size : 4 ≤ C.card) (noW1 : noAxisCube L) :
    ∃ edges : Fin 3 → Cell n, distinctRowsCols edges ∧
      isForestOfThree (supportPair L ∘ edges) C ∧
      slotMap L (det3 K false (Prod.fst ∘ edges) (Prod.snd ∘ edges)) ≠ 0 := by
  have strict {A : Finset (Fin n)} (h : A ⊆ C) (lt : A.card < C.card) : A ⊂ C :=
    ⟨h,fun e ↦ (not_le.mpr lt) (card_le_card e)⟩
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < C.card by omega)
  have s₁ : ({r} : Finset (Fin n)) ⊆ C := singleton_subset_iff.mpr hr
  obtain ⟨a,i,ic,ir,ia,a2,sa⟩ := crossing noW1 m
    (strict s₁ (by simp;omega)) (singleton_nonempty _)
  have s₂ := insert_subset ic s₁
  obtain ⟨b,j,jc,ji,jb,b2,sb⟩ := crossing noW1 m
    (strict s₂ (by rw [card_insert_of_notMem ir,card_singleton];omega))
    (insert_nonempty ..)
  have s₃ := insert_subset jc s₂
  obtain ⟨c,k,kc,kj,ck,c2,sc⟩ := crossing noW1 m
    (strict s₃ (by rw [card_insert_of_notMem ji,card_insert_of_notMem ir,card_singleton];omega))
    (insert_nonempty ..)
  have ja : j ∉ supportPair L a := fun h ↦ ji (sa h)
  have ka : k ∉ supportPair L a := fun h ↦ kj (mem_insert_of_mem (sa h))
  have kb : k ∉ supportPair L b := fun h ↦ kj (sb h)
  have ab : supportPair L a ≠ supportPair L b := fun e ↦ ja (e.symm ▸ jb)
  have ac : supportPair L a ≠ supportPair L c := fun e ↦ ka (e.symm ▸ ck)
  have bc : supportPair L b ≠ supportPair L c := fun e ↦ kb (e.symm ▸ ck)
  refine ⟨![a,b,c],distinctCells (disjointAxes noW1 a2 b2 ab)
    (disjointAxes noW1 a2 c2 ac) (disjointAxes noW1 b2 c2 bc),
    ⟨r,i,j,k,hr,ic,jc,kc,ir,ji,kj,a2,b2,c2,ia,sa,jb,sb,ck,sc⟩,?_⟩
  rw [upperZero (crossZero noW1 m a2 b2 (sa.trans s₂) ab)
    (crossZero noW1 m a2 c2 (sa.trans s₂) ac)
    (crossZero noW1 m b2 c2 (sb.trans s₃) bc)]
  exact childCoeff ia jb ck ja ka kb

end PermExit1.F3
