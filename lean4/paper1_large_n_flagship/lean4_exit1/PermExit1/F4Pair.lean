module

public import PermExit1.F4Transform

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_Chi.Kernel
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def rest (j k : Fin n) := (univ.erase j).erase k

theorem third (n3 : 3 ≤ n) (a b : Fin n) : ∃ i, i ≠ a ∧ i ≠ b := by
  by_contra! h
  have hh : (univ : Finset (Fin n)) ⊆ {a,b} := by
    intro i _
    by_cases hi : i = a
    · simp [hi]
    · simp [h i hi]
  have : (univ : Finset (Fin n)).card ≤ 2 := (card_le_card hh).trans (by
    by_cases he : a = b <;> simp [he])
  simp at this
  omega

theorem three_zero [CharZero K] (n3 : 3 ≤ n) (x : Fin n → K)
    (h : ∀ a b, a ≠ b → x a + x b = 0) (a : Fin n) : x a = 0 := by
  obtain ⟨b,ba,_⟩ := third n3 a a
  obtain ⟨c,ca,cb⟩ := third n3 a b
  apply neg_eq_self.mp
  linear_combination h c b cb - h c a ca - h b a ba

def col (s : SigmaN n) (x : Fin n → K) := ∑ a, rowSign K s a * x a

def spot (K : Type u) [Field K] (a i : Fin n) : K := if i = a then 1 else 0

@[simp] theorem col_spot (K : Type u) [Field K] (s : SigmaN n) (a : Fin n) :
    col s (spot K a) = rowSign K s a := by simp [col,spot]

def tailProd (j k : Fin n) (s : SigmaN n) (x : Fin n → Fin n → K) :=
  ∏ l ∈ rest j k, col s (x l)

variable [CharZero K]

theorem flip_weight (K : Type u) [Field K] (i : Fin n) (hi : i.val ≠ 0) (s : SigmaN n) :
    signWeight K (flipRow i s) = - signWeight K s := by
  have he := Char.flip_chi K univ i hi s
  simp only [mem_univ,↓reduceIte,neg_one_mul,Char.chi] at he
  rw [signWeight,he,signWeight,neg_div]

omit [Field K] [CharZero K] in
theorem flip_const (f : SigmaN n → K)
    (h : ∀ i : Fin n, i.val ≠ 0 → ∀ s, f (flipRow i s) = f s) (s t : SigmaN n) :
    f s = f t := by
  suffices ∀ E : Finset (Fin n), ∀ u : SigmaN n,
      (∀ i, i ∉ E → u.val i = t.val i) → f u = f t from this univ s (by simp)
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro u hu
    rw [show u = t from Subtype.ext (funext fun i => hu i (by simp))]
  | @insert i E hi ih =>
    intro u hu
    by_cases he : u.val i = t.val i
    · apply ih
      intro j hj
      by_cases hji : j = i
      · exact hji ▸ he
      · exact hu j (by simp [hji,hj])
    have hn : i.val ≠ 0 := fun e => he ((u.property i e).trans (t.property i e).symm)
    rw [← h i hn u]
    apply ih
    intro j hj
    by_cases hji : j = i
    · subst j
      cases a : u.val i <;> cases b : t.val i <;> simp_all [flipRow]
    · simp [flipRow,hn,hji,hu j (by simp [hji,hj])]

theorem pair_constant (n3 : 3 ≤ n) (j k : Fin n) (jk : j ≠ k) (f : SigmaN n → K)
    (h : ∀ x, ∑ s, signWeight K s * f s * tailProd j k s x = 0) :
    ∀ s t, f s = f t := by
  apply flip_const
  intro i hi t
  let z : Fin n := ⟨0,by omega⟩
  have iz : i ≠ z := fun he => hi (congrArg Fin.val he)
  let e : ↥(rest j k) ≃ ↥(rest z i) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_coe,rest,rest,card_erase_of_mem (by simp [jk.symm]),
      card_erase_of_mem (show i ∈ univ.erase z by simp [iz]),card_erase_of_mem (mem_univ j),card_erase_of_mem (mem_univ z)])
  let test := fun a => spot K z + rowSign K t a • spot K a
  let x := fun l => if hl : l ∈ rest j k then test (e ⟨l,hl⟩).val else 0
  have hp (s) : tailProd j k s x =
      ∏ a ∈ rest z i, (1 + rowSign K s a * rowSign K t a) := by
    unfold tailProd
    rw [← prod_attach,← prod_attach (rest z i)]
    apply Fintype.prod_equiv e
    intro l
    simp [x,l.property,test,col,spot,mul_add,sum_add_distrib,Char.sign_first K s z rfl]
  have hc : tailProd j k (flipRow i t) x = tailProd j k t x := by
    rw [hp,hp]
    apply prod_congr rfl
    intro a ha
    simp [rowSign_flip,hi,(mem_erase.mp ha).1]
  have hn : tailProd j k t x ≠ 0 := by rw [hp]; simp [rowSign_sq]
  have ne : flipRow i t ≠ t := by
    intro he
    have h' := rowSign_flip K i t i
    rw [he] at h'
    simp [hi] at h'
    exact sign_ne K t i (neg_eq_self.mp h'.symm)
  have hh := h x
  rw [← add_sum_erase _ _ (mem_univ t),← add_sum_erase _ _ (mem_erase.mpr
    ⟨ne,mem_univ _⟩),sum_eq_zero,add_zero,flip_weight K i hi,hc] at hh
  · apply mul_left_cancel₀ (weight_ne K t)
    apply mul_right_cancel₀ hn
    linear_combination -hh
  · intro s hs
    obtain ⟨hsf,hst⟩ := mem_erase.mp hs
    obtain ⟨a,ha,hat⟩ : ∃ a ∈ rest z i, s.val a ≠ t.val a := by
      by_contra! hh
      have he (a : Fin n) (hai : a ≠ i) : s.val a = t.val a := by
        by_cases haz : a = z
        · subst a; rw [s.property z rfl,t.property z rfl]
        · exact hh a (by simp [rest,haz,hai])
      by_cases hsi : s.val i = t.val i
      · exact (mem_erase.mp hst).1 (Subtype.ext (funext fun a => by
          by_cases hai : a = i
          · exact hai ▸ hsi
          · exact he a hai))
      apply hsf
      apply Subtype.ext
      funext a
      by_cases hai : a = i
      · subst a; cases b : s.val i <;> cases c : t.val i <;> simp_all [flipRow]
      · simp [flipRow,hai,hi,he a hai]
    rw [hp,prod_eq_zero ha,mul_zero]
    cases b : s.val a <;> cases c : t.val a <;> simp_all [rowSign]

end PermExit1.F4_Chi.Kernel
