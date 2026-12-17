module
public import PermAllN.Wave93.Shadow

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

abbrev Circle (j : ℕ) := Fin (2*j+1)

theorem twice_inj {j : ℕ} {x y : Circle j} (h : x+x = y+y) : x = y := by
  have a (z : Circle j) : (z+z).val = 2*z.val ∨ (z+z).val + (2*j+1) = 2*z.val := by
    rw [Fin.val_add,← two_mul]
    by_cases hh : 2*z.val < 2*j+1
    · exact Or.inl (Nat.mod_eq_of_lt hh)
    right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have he := a x
  rw [h] at he
  have := a y
  apply Fin.ext
  omega

def shade {j : ℕ} : Option (Circle j) → Option (Circle j) → Circle j
  | some x, some y => x+y
  | some x, none => x+x
  | none, some y => y+y
  | none, none => 0

theorem shade_symm {j} (x y : Option (Circle j)) : shade x y = shade y x := by
  cases x <;> cases y <;> simp [shade,add_comm]

theorem shade_inj {j} {x y z : Option (Circle j)} (h : shade x y = shade x z)
    (a : y ≠ x) (b : z ≠ x) : y = z := by
  cases x <;> cases y <;> cases z <;> simp [shade] at * <;> first
    | exact twice_inj h
    | contradiction
    | exact (b h.symm).elim
    | exact h

variable {j : ℕ} (f : Fin n → Option (Circle j))

def color (S : Face n) : Circle j := by
  classical
  exact if h : ∃ c, ∀ x y, x ≠ y → S = {x,y} → shade (f x) (f y) = c
    then h.choose else 0

theorem color_pair {x y : Fin n} (h : x ≠ y) :
    color f {x,y} = shade (f x) (f y) := by
  unfold color
  split
  next e => exact (e.choose_spec x y h rfl).symm
  next e =>
    exfalso
    apply e
    refine ⟨shade (f x) (f y),?_⟩
    intro a b hab he
    have ha : a ∈ ({x,y} : Face n) := by rw [he]; simp
    have hb : b ∈ ({x,y} : Face n) := by rw [he]; simp
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      first | contradiction | rfl | exact shade_symm _ _

def Matching (V : Face n) (H D : Finset (Face n)) :=
  D ⊆ H ∧ (∀ e ∈ D, e ⊆ V ∧ e.card = 2) ∧
    ∀ x ∈ V, (D.filter (fun e => x ∈ e)).card = 1

theorem matching_exists (V : Face n) (H : Finset (Face n)) (hv : V.card = 2*j+2)
    (hh : (V.powersetCard 2 \ H).card ≤ 2*j) : ∃ D, Matching V H D := by
  classical
  let g : V ≃ Option (Circle j) := Fintype.equivOfCardEq (by simp [Circle,hv])
  let u := fun x : Fin n => if hx : x ∈ V then g ⟨x,hx⟩ else none
  have inj : Set.InjOn u V := by
    intro x hx y hy h
    simp only [u,dite_eq_left (show x ∈ V from hx),dite_eq_left (show y ∈ V from hy)] at h
    exact congrArg Subtype.val (g.injective h)
  have ht : ((V.powersetCard 2 \ H).image (color u)).card <
      (univ : Finset (Circle j)).card := by
    rw [card_univ,Fintype.card_fin]
    exact Nat.lt_succ_of_le (card_image_le.trans hh)
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card ht
  let D := (V.powersetCard 2).filter (fun e => color u e = c)
  refine ⟨D,?_,fun _ he => mem_powersetCard.mp (mem_filter.mp he).1,?_⟩
  · intro e he
    by_contra hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    exact hc (mem_image.mpr ⟨e,mem_sdiff.mpr ⟨h₁,hn⟩,h₂⟩)
  intro x hx
  let r := fun y => shade (u x) (u y)
  have ri : Set.InjOn r (V.erase x) := by
    intro a ha b hb eq
    obtain ⟨ha',ha⟩ := mem_erase.mp ha
    obtain ⟨hb',hb⟩ := mem_erase.mp hb
    exact inj ha hb (shade_inj eq (fun e => ha' (inj ha hx e)) (fun e => hb' (inj hb hx e)))
  have all : (V.erase x).image r = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn ri,card_erase_of_mem hx,hv,card_univ,Fintype.card_fin]
    omega
  obtain ⟨y,hy,he⟩ := mem_image.mp (show c ∈ (V.erase x).image r by rw [all]; simp)
  obtain ⟨hne,hyv⟩ := mem_erase.mp hy
  apply card_eq_one.mpr
  refine ⟨{x,y},?_⟩
  ext e
  rw [mem_singleton]
  constructor
  · intro he'
    obtain ⟨he',hx'⟩ := mem_filter.mp he'
    obtain ⟨hv',hc'⟩ := mem_filter.mp he'
    obtain ⟨hs,hsize⟩ := mem_powersetCard.mp hv'
    obtain ⟨z,hz⟩ := card_eq_one.mp (show (e.erase x).card = 1 by
      rw [card_erase_of_mem hx',hsize])
    have hzx : z ∈ e.erase x := by simp [hz]
    have hzx' := (mem_erase.mp hzx).1
    have ez : e = {x,z} := by rw [← hz,insert_erase hx']
    rw [ez,color_pair u hzx'.symm] at hc'
    have hyz : z = y := ri (mem_erase.mpr ⟨hzx',hs (mem_of_mem_erase hzx)⟩)
      hy (hc'.trans he.symm)
    rw [ez,hyz]
  · rintro rfl
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hx (singleton_subset_iff.mpr hyv),by simp [hne.symm]⟩,
        (color_pair u hne.symm).trans he⟩,by simp⟩

end PermAllN.Wave93
