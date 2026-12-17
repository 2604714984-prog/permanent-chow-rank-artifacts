module
public import PermAllN.Wave93B.Clique

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

variable {U : Submodule K (V K n)} {D : Fin n → Fin n → V K n} {r l : Fin n}

theorem hit_term {x : V K n} (ht : t ∉ B) (hp : Supported t B 2 x)
    (hi : i ∈ B) (_hj : j ∈ B) (hk : k ∈ B) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hx : ∀ l ∈ B, l ≠ i → l ≠ j → x {t,l}=0) :
    x ⋄ E K i k = x {t,j} • unit K {t,i,j,k} := by
  have hit : i ≠ t := by grind
  have hkt : k ≠ t := by grind
  have he : ({i,k} : Face n) ∪ {t,j} = {t,i,j,k} := by ext;simp;tauto
  have hd : Disjoint ({i,k} : Face n) {t,j} := by simp [hit.symm,hkt.symm,hij.symm,hjk]
  rw [E_dist hik,sqMul_comm,← he]
  funext S
  rw [sqMul_unit_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : S = ({i,k} : Face n) ∪ {t,j}
  · rw [h,ite_eq_left subset_union_left,union_sdiff_cancel_left hd]
    simp [unit]
  rw [unit,ite_eq_right h,mul_zero]
  split
  · rename_i hsub
    by_contra hn
    obtain ⟨l,hl,he⟩ := free_pair ht hp hn
    have hli : l ≠ i := by
      have e : l ∈ S \ {i,k} := by rw [he];simp
      exact fun eq => (mem_sdiff.mp e).2 (by simp [eq])
    have hlj : l ≠ j := by
      intro e
      apply h
      rw [← e,← he,union_sdiff_of_subset hsub]
    rw [he] at hn
    exact hn (hx _ hl hli hlj)
  rfl

theorem free_edge (ht : t ∉ B) (hf : Flat B U)
    (hp : ∀ i j, Supported t B 2 (D i j)) (hc : linked B i D U) (hD : D i i = 0)
    (hi : i ∈ B) (hj : j ∈ B.erase i) (hk : k ∈ B.erase i) (hne : j ≠ k)
    (ha : alpha D t i j + alpha D t i k ≠ 0) :
    unit K {t,i,j,k} ∈ wall U i := by
  have hit : i ≠ t := by grind
  obtain ⟨ji,hj'⟩ := mem_erase.mp hj
  obtain ⟨ki,hk'⟩ := mem_erase.mp hk
  have e := hc j hj' i hi k hk'
  unfold swapD at e
  rw [hD,E_same,map_zero,LinearMap.zero_apply,map_zero,add_zero,sub_zero,
    hit_term ht (hp i j) hi hj' hk' ji.symm ki.symm hne (off_error ht hit hj' hf hc),
    hit_term ht (hp i k) hi hk' hj' ki.symm ji.symm hne.symm (off_error ht hit hk' hf hc),
    show ({t,i,k,j} : Face n)={t,i,j,k} by ext;simp;tauto,← add_smul] at e
  refine ⟨cancel_scalar ha e,?_⟩
  intro S hs
  exact ite_eq_right (show S ≠ {t,i,j,k} by rintro rfl;simp at hs)

theorem free_vanish [CharZero K] (ht : t ∉ B) (hf : Flat B U)
    (hp : ∀ i j, Supported t B 2 (D i j)) (hc : ∀ i ∈ B, linked B i D U)
    (hD : ∀ i, D i i=0) (hs : ∀ i j, D i j = D j i) :
    ∀ i ∈ B, ∀ j ∈ B, D i j=0 := by
  have hz (i) (hi : i ∈ B) := alpha_zeros ht hi hf (hc i hi)
    (fun _ hj _ hk hne => free_edge ht hf hp (hc i hi) (hD i) hi hj hk hne)
  intro i hi j hj
  by_cases hij : i=j
  · subst j;exact hD i
  apply supported_zero ht (hp i j)
  intro l hl
  by_cases h : l=j
  · subst l;exact hz i hi j (mem_erase.mpr ⟨Ne.symm hij,hj⟩)
  by_cases h' : l=i
  · subst l;rw [hs]
    exact hz j hj i (mem_erase.mpr ⟨hij,hi⟩)
  exact off_error ht (by grind) hj hf (hc i hi) _ hl h' h

end Star

end PermAllN.Wave93B

