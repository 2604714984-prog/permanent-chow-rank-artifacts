module

public import PermExit1P2.SwapEntropy

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Swap

variable {n k l : ℕ} {U S T : Flags n} {D : Finset (Flags n)} {i : Fin n}

abbrev all (n k : ℕ) : Finset (Flags n) := univ.powersetCard k

theorem memAll : S ∈ all n k ↔ S.card = k := by simp [all]

theorem up (a : S ∈ all n k) :
    ((all n (k+1)).filter (S ⊆ ·)).card=n-k := by
  have h := memAll.mp a
  have e : (all n (k+1)).filter (S ⊆ ·) = Sᶜ.image (fun j => insert j S) := by
    ext T
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨g,d⟩
      have t : (T \ S).card=1 := by rw [card_sdiff_of_subset d,h,memAll.mp g];omega
      obtain ⟨i,u⟩ := card_eq_one.mp t
      have q : i ∈ T \ S := by simp [u]
      refine ⟨i,mem_compl.mpr (mem_sdiff.mp q).2,?_⟩
      rw [← singleton_union,← u,sdiff_union_of_subset d]
    rintro ⟨j,hj,rfl⟩
    exact ⟨memAll.mpr (by rw [card_insert_of_notMem (mem_compl.mp hj),h]),subset_insert _ _⟩
  rw [e,card_image_of_injOn,card_compl,Fintype.card_fin,h]
  intro i hi j _ f
  dsimp only at f
  exact (mem_insert.mp (f ▸ mem_insert_self i S : i ∈ insert j S)).resolve_right (mem_compl.mp hi)

theorem down (a : T ∈ all n (k+1)) :
    ((all n k).filter (· ⊆ T)).card=k+1 := by
  have h := memAll.mp a
  have e : (all n k).filter (· ⊆ T) = T.image (fun j => T.erase j) := by
    ext S
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨g,d⟩
      have t : (T \ S).card=1 := by rw [card_sdiff_of_subset d,h,memAll.mp g];omega
      obtain ⟨i,u⟩ := card_eq_one.mp t
      have q : i ∈ T \ S := by simp [u]
      refine ⟨i,(mem_sdiff.mp q).1,?_⟩
      ext j
      have l : j ∈ T \ S ↔ j=i := by rw [u,mem_singleton]
      rw [mem_sdiff] at l
      rw [mem_erase,ne_eq,← l]
      exact ⟨fun ⟨b,c⟩ => by by_contra v;exact b ⟨c,v⟩,
        fun z => ⟨fun b => b.2 z,d z⟩⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨memAll.mpr (by rw [card_erase_of_mem hj,h];omega),erase_subset _ _⟩
  rw [e,card_image_of_injOn,h]
  intro i hi j _ g
  dsimp only at g
  by_contra l
  have q : i ∈ T.erase j := mem_erase.mpr ⟨l,hi⟩
  rw [← g] at q
  exact notMem_erase _ _ q

def boundary (n k : ℕ) (F : Flags n → Flags n → ℝ) :=
  ∑ S ∈ all n k, ∑ T ∈ all n (k+1), if S ⊆ T then F S T else 0

def edges (n k : ℕ) : ℝ := n.choose k*(↑(n-k:ℕ):ℝ)

def forward (n k : ℕ) (f g : Flags n → ℝ) :=
  boundary n k (fun S T => max (f S-g T) 0)/edges n k

def backward (n k : ℕ) (f g : Flags n → ℝ) :=
  boundary n k (fun S T => max (g T-f S) 0)/edges n k

theorem marginal (f g : Flags n → ℝ) (k : ℕ) :
    boundary n k (fun S _ => f S) = volume (all n k) f * ↑(n-k:ℕ) ∧
    boundary n k (fun _ T => g T) = volume (all n (k+1)) g * ↑(k+1:ℕ) := by
  unfold boundary volume
  rw [sum_mul,sum_mul]
  constructor
  · exact sum_congr rfl (fun S hs => by rw [← sum_filter,sum_const,nsmul_eq_mul,up hs,mul_comm])
  rw [sum_comm]
  exact sum_congr rfl (fun T ht => by rw [← sum_filter,sum_const,nsmul_eq_mul,down ht,mul_comm])

theorem balance (hk : k < n) (f g : Flags n → ℝ) :
    backward n k f g = forward n k f g+rate n (k+1) g-rate n k f := by
  have h : boundary n k (fun S T => max (g T-f S) 0) =
      boundary n k (fun S T => max (f S-g T) 0)+boundary n k (fun _ T => g T)
      - boundary n k (fun S _ => f S) := by
    unfold boundary
    rw [← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun T _ => ?_
    split
    · dsimp only
      rcases le_total (g T) (f S) with a|a
      · rw [max_eq_right (by linarith),max_eq_left (by linarith)];ring
      rw [max_eq_left (by linarith),max_eq_right (by linarith)];ring
    ring
  have z : edges n k = n.choose (k+1)*(↑(k+1:ℕ):ℝ) := by
    unfold edges
    exact_mod_cast (Nat.choose_succ_right_eq n k).symm
  have p : 0 < n-k := by omega
  unfold forward backward
  rw [h,(marginal f g k).1,(marginal f g k).2,sub_div,add_div]
  congr 1
  · congr 1
    rw [z,mul_div_mul_right _ _ (by positivity)]
    rfl
  rw [edges,mul_div_mul_right _ _ (by positivity)]
  rfl

