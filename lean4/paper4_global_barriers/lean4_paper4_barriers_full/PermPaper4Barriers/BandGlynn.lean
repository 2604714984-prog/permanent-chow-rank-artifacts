module
public import PermPaper4Barriers.BandFourier
public import PermPaper4Barriers.GradModel
public import Mathlib.Data.Fintype.Perm

/- Integer sign fibers adapted from the frozen all-n ClosedTransfer proof.
   Here the coefficient identity is applied directly to the physical products. -/
open MvPolynomial Finset
noncomputable section
namespace PermPaper4Barriers.Band
@[expose] public section

/-- Sign entry of the Glynn factor indexed by `σ : Fin (n - 1) → Bool` at row `r : Fin n`. -/
def glynnSign (n : ℕ) (σ : Fin (n - 1) → Bool) (r : Fin n) : ℤ :=
  if h : r.val = 0 then 1 else if σ ⟨r.val - 1, by omega⟩ then -1 else 1

/-- Overall parity weight `∏_{k} (-1)^{σ k} ∈ {±1}` of the Glynn summand `σ`. -/
def glynnParity (n : ℕ) (σ : Fin (n - 1) → Bool) : ℤ :=
  ∏ k : Fin (n - 1), if σ k then -1 else 1

theorem glynnSign_val_zero {n : ℕ} (σ : Fin (n - 1) → Bool) (r : Fin n) (hr : r.val = 0) :
    glynnSign n σ r = 1 := by
  unfold glynnSign
  simp [hr]

theorem glynnSign_val_pos {n : ℕ} (σ : Fin (n - 1) → Bool) (r : Fin n) (hr : r.val ≠ 0) :
    glynnSign n σ r = if σ ⟨r.val - 1, by omega⟩ then -1 else 1 := by
  unfold glynnSign
  simp [hr]

theorem prod_glynnSign_eq_pow_count {n : ℕ} (σ : Fin (n - 1) → Bool) (f : Fin n → Fin n) :
    (∏ c : Fin n, glynnSign n σ (f c)) =
      ∏ k : Fin (n - 1),
        (if σ k then (-1 : ℤ) else 1) ^
          (Finset.univ.filter (fun c : Fin n => (f c).val = k.val + 1)).card := by
  by_cases hn2 : 2 ≤ n
  · have hsplit :
        (∏ c : Fin n, glynnSign n σ (f c)) =
          (∏ c ∈ Finset.univ.filter (fun c : Fin n => (f c).val = 0), glynnSign n σ (f c)) *
            (∏ c ∈ Finset.univ.filter (fun c : Fin n => (f c).val ≠ 0), glynnSign n σ (f c)) := by
      simpa only [not_not] using
        (Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun c : Fin n => (f c).val = 0) (fun c => glynnSign n σ (f c))).symm
    rw [hsplit]
    have hzero :
        ∏ c ∈ Finset.univ.filter (fun c : Fin n => (f c).val = 0), glynnSign n σ (f c) = 1 := by
      refine Finset.prod_eq_one ?_
      intro c hc
      exact glynnSign_val_zero σ (f c) (Finset.mem_filter.mp hc).2
    rw [hzero, one_mul]
    let proj : Fin n → Fin (n - 1) := fun c => ⟨(f c).val - 1, by omega⟩
    have hfiber :
        ∏ c ∈ Finset.univ.filter (fun c : Fin n => (f c).val ≠ 0), glynnSign n σ (f c) =
          ∏ k : Fin (n - 1),
            ∏ c ∈ (Finset.univ.filter (fun c : Fin n => (f c).val ≠ 0)).filter
                (fun c => proj c = k),
              glynnSign n σ (f c) := by
      exact (Finset.prod_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun c : Fin n => (f c).val ≠ 0))
        (t := Finset.univ)
        (g := proj)
        (fun _ _ => Finset.mem_univ _)
        (f := fun c => glynnSign n σ (f c))).symm
    rw [hfiber]
    refine Finset.prod_congr rfl ?_
    intro k _
    have hset :
        (Finset.univ.filter (fun c : Fin n => (f c).val ≠ 0)).filter (fun c => proj c = k) =
          Finset.univ.filter (fun c : Fin n => (f c).val = k.val + 1) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, proj]
      constructor
      · rintro ⟨hne, hsub⟩
        omega
      · intro heq
        exact ⟨by omega, by omega⟩
    rw [hset]
    have hconst :
        ∀ c ∈ Finset.univ.filter (fun c : Fin n => (f c).val = k.val + 1),
          glynnSign n σ (f c) = if σ k then (-1 : ℤ) else 1 := by
      intro c hc
      have hval : (f c).val = k.val + 1 := (Finset.mem_filter.mp hc).2
      rw [glynnSign_val_pos σ (f c) (by omega)]
      have hfin : (⟨(f c).val - 1, by omega⟩ : Fin (n - 1)) = k := Fin.ext (by dsimp; omega)
      rw [hfin]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  · cases n with
    | zero => simp
    | succ m =>
      have hm : m = 0 := by omega
      subst hm
      have hval0 : ∀ c : Fin 1, (f c).val = 0 := fun c => Fin.eq_zero (f c) ▸ rfl
      have hlhs : ∏ c : Fin 1, glynnSign 1 σ (f c) = 1 :=
        Finset.prod_eq_one fun c _ => glynnSign_val_zero σ (f c) (hval0 c)
      rw [hlhs]
      simp

theorem sum_bool_pow_parity (m : ℕ) :
    (∑ b : Bool, (if b then (-1 : ℤ) else 1) ^ (m + 1)) = if Odd m then 2 else 0 := by
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_pow]
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hnot : ¬ Odd m := by rw [Nat.not_odd_iff_even]; exact ⟨k, hk⟩
    simp only [hnot, ↓reduceIte]
    have hodd : Odd (m + 1) := ⟨k, by omega⟩
    rw [hodd.neg_one_pow]
    ring
  · have hodd : Odd m := ⟨k, hk⟩
    simp only [hodd, ↓reduceIte]
    have heven : Even (m + 1) := ⟨k + 1, by omega⟩
    rw [heven.neg_one_pow]
    ring

theorem all_pos_rows_odd_iff_bijective {n : ℕ} (f : Fin n → Fin n) :
    (∀ k : Fin (n - 1),
      Odd (Finset.univ.filter (fun c : Fin n => (f c).val = k.val + 1)).card) ↔
      Function.Bijective f := by
  constructor
  · intro hall
    have hcard_ge : ∀ r : Fin n, r.val ≠ 0 →
        1 ≤ (Finset.univ.filter (fun c : Fin n => f c = r)).card := by
      intro r hr
      let k : Fin (n - 1) := ⟨r.val - 1, by omega⟩
      have hodd := hall k
      have hset :
          Finset.univ.filter (fun c : Fin n => f c = r) =
            Finset.univ.filter (fun c : Fin n => (f c).val = k.val + 1) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, k]
        omega
      rw [hset]
      rcases hodd with ⟨m, hm⟩
      omega
    have hsum_all :
        ∑ r : Fin n, (Finset.univ.filter (fun c : Fin n => f c = r)).card = n := by
      have h := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin n))) (f := f)
        (fun _ _ => Finset.mem_univ _)
      simpa using h.symm
    cases n with
    | zero =>
      exact ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    | succ m =>
      have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin (m + 1))))
        (f := fun r : Fin (m + 1) => (Finset.univ.filter (fun c : Fin (m + 1) => f c = r)).card)
        (a := (0 : Fin (m + 1))) (Finset.mem_univ _)
      rw [hsum_all] at hsplit
      have hge_each :
          ∀ r ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0,
            1 ≤ (Finset.univ.filter (fun c : Fin (m + 1) => f c = r)).card := by
        intro r hr
        have hne : r ≠ 0 := Finset.ne_of_mem_erase hr
        exact hcard_ge r (fun hz => hne (Fin.ext hz))
      have hcard_erase : ((Finset.univ : Finset (Fin (m + 1))).erase 0).card = m := by
        simp
      have hsum_ge :
          m ≤ ∑ r ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0,
            (Finset.univ.filter (fun c : Fin (m + 1) => f c = r)).card := by
        calc
          m = ∑ _r ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0, 1 := by simp [hcard_erase]
          _ ≤ _ := Finset.sum_le_sum hge_each
      have hzero_le : (Finset.univ.filter (fun c : Fin (m + 1) => f c = 0)).card ≤ 1 := by
        linarith
      have hne_ge2 :
          ∀ r ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0,
            (Finset.univ.filter (fun c : Fin (m + 1) => f c = r)).card = 1 := by
        intro r hr
        have hne : r ≠ 0 := Finset.ne_of_mem_erase hr
        have hne_val : r.val ≠ 0 := fun hv => hne (Fin.ext hv)
        let k : Fin m := ⟨r.val - 1, by omega⟩
        have hodd := hall k
        have hset :
            Finset.univ.filter (fun c : Fin (m + 1) => f c = r) =
              Finset.univ.filter (fun c : Fin (m + 1) => (f c).val = k.val + 1) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, k]
          omega
        have hge_r : 1 ≤ (Finset.univ.filter (fun c : Fin (m + 1) => f c = r)).card :=
          hge_each r hr
        rw [hset] at hge_r ⊢
        rcases hodd with ⟨q, hq⟩
        by_contra hne1
        have hge3 :
            3 ≤ (Finset.univ.filter (fun c : Fin (m + 1) => (f c).val = k.val + 1)).card := by
          omega
        have hrest_ge :
            m - 1 ≤ ∑ r' ∈ ((Finset.univ : Finset (Fin (m + 1))).erase 0).erase r,
              (Finset.univ.filter (fun c : Fin (m + 1) => f c = r')).card := by
          have hcard2 : (((Finset.univ : Finset (Fin (m + 1))).erase 0).erase r).card = m - 1 := by
            rw [Finset.card_erase_of_mem hr, hcard_erase]
          calc
            m - 1 = ∑ _r' ∈ ((Finset.univ : Finset (Fin (m + 1))).erase 0).erase r, 1 := by
              simp [hcard2]
            _ ≤ _ := Finset.sum_le_sum fun r' hr' =>
              hge_each r' (Finset.mem_of_mem_erase hr')
        have hsplit2 := Finset.add_sum_erase
          (s := (Finset.univ : Finset (Fin (m + 1))).erase 0)
          (f := fun r' : Fin (m + 1) =>
            (Finset.univ.filter (fun c : Fin (m + 1) => f c = r')).card) hr
        rw [hset] at hsplit2
        omega
      have hsum_erase_eq :
          ∑ r ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0,
            (Finset.univ.filter (fun c : Fin (m + 1) => f c = r)).card = m := by
        rw [Finset.sum_congr rfl hne_ge2]
        simp [hcard_erase]
      have hzero_eq : (Finset.univ.filter (fun c : Fin (m + 1) => f c = 0)).card = 1 := by
        omega
      have hsurj : Function.Surjective f := by
        intro r
        have hpos : 0 < (Finset.univ.filter (fun c : Fin (m + 1) => f c = r)).card := by
          by_cases hr0 : r = 0
          · subst hr0; omega
          · have hr : r ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0 :=
              Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ r⟩
            rw [hne_ge2 r hr]
            omega
        rcases Finset.card_pos.mp hpos with ⟨c, hc⟩
        exact ⟨c, (Finset.mem_filter.mp hc).2⟩
      exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  · intro hbij k
    let r : Fin n := ⟨k.val + 1, by omega⟩
    rcases hbij.2 r with ⟨c0, hc0⟩
    have hset : Finset.univ.filter (fun c : Fin n => (f c).val = k.val + 1) = {c0} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hv
        exact hbij.1 (by rw [hc0]; exact Fin.ext hv)
      · intro hc
        subst hc
        exact congrArg Fin.val hc0
    rw [hset, Finset.card_singleton]
    exact odd_one

theorem glynn_weight_int (n : ℕ) (f : Fin n → Fin n) :
    (∑ σ : Sign n, glynnParity n σ * ∏ c, glynnSign n σ (f c)) =
      (2 : ℤ) ^ (n-1) * if Function.Bijective f then 1 else 0 := by
  have hterm : ∀ σ : Fin (n - 1) → Bool,
      glynnParity n σ * (∏ c : Fin n, glynnSign n σ (f c)) =
        ∏ k : Fin (n - 1),
          (if σ k then (-1 : ℤ) else 1) ^
            ((Finset.univ.filter (fun c : Fin n => (f c).val = k.val + 1)).card + 1) := by
    intro σ
    rw [prod_glynnSign_eq_pow_count σ f, glynnParity, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro k _
    rw [pow_succ']
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (f := fun (k : Fin (n - 1)) (b : Bool) =>
      (if b then (-1 : ℤ) else 1) ^
        ((Finset.univ.filter (fun c : Fin n => (f c).val = k.val + 1)).card + 1))]
  simp_rw [sum_bool_pow_parity]
  by_cases hbij : Function.Bijective f
  · simp only [hbij, ↓reduceIte, mul_one]
    have hall := (all_pos_rows_odd_iff_bijective f).mpr hbij
    have hprod :
        ∏ k : Fin (n - 1),
          (if Odd (Finset.univ.filter (fun c : Fin n => (f c).val = k.val + 1)).card
            then (2 : ℤ) else 0) =
          ∏ _k : Fin (n - 1), (2 : ℤ) := by
      refine Finset.prod_congr rfl ?_
      intro k _
      have hk := hall k
      simp only [hk, ↓reduceIte]
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hbij, ↓reduceIte, mul_zero]
    have hnot : ¬ ∀ k : Fin (n - 1),
        Odd (Finset.univ.filter (fun c : Fin n => (f c).val = k.val + 1)).card := by
      intro hall
      exact hbij ((all_pos_rows_odd_iff_bijective f).mp hall)
    push Not at hnot
    rcases hnot with ⟨k0, hk0⟩
    have hnotodd : ¬ Odd (Finset.univ.filter (fun c : Fin n => (f c).val = k0.val + 1)).card :=
      Nat.not_odd_iff_even.mpr hk0
    exact Finset.prod_eq_zero (Finset.mem_univ k0) (by simp only [hnotodd, ↓reduceIte])


def grid (K : Type) [Field K] (n : ℕ) (s : Sign n) (p : Fin n × (Fin n × Fin n)) : K :=
  if p.1 = p.2.2 then (glynnSign n s p.2.1 : K) else 0

def permanent (K : Type) [Field K] (n : ℕ) : MvPolynomial (Fin n × Fin n) K :=
  ∑ σ : Equiv.Perm (Fin n), ∏ c : Fin n, X (σ c,c)

theorem glynn_weight (K : Type) [Field K] (n : ℕ) (f : Fin n → Fin n) :
    (∑ s : Sign n, chi K univ s * ∏ c, (glynnSign n s (f c) : K)) =
      if Function.Bijective f then (2 : K)^(n-1) else 0 := by
  have h := congrArg (Int.cast : ℤ → K) (glynn_weight_int n f)
  simpa [glynnParity,chi,bit,apply_ite,Int.cast_prod] using h

theorem grid_expand (K : Type) [Field K] (n : ℕ) (s : Sign n) :
    (Grad.splitForm (grid K n s)).val =
      ∑ f : Fin n → Fin n, C (∏ c, (glynnSign n s (f c) : K)) * ∏ c, X (f c,c) := by
  have h (c : Fin n) : Grad.linear (fun p => grid K n s (c,p)) =
      ∑ r : Fin n, C (glynnSign n s r : K) * X (r,c) := by
    rw [Grad.linear, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro r _
    rw [sum_eq_single_of_mem c (mem_univ _)]
    · simp [grid]
    intro j _ hj
    simp [grid,Ne.symm hj]
  change (∏ c, Grad.linear (fun p => grid K n s (c,p))) = _
  simp only [h,Fintype.prod_sum,prod_mul_distrib,map_prod]

theorem permanent_maps (K : Type) [Field K] (n : ℕ) :
    permanent K n =
      ∑ f ∈ (univ : Finset (Fin n → Fin n)).filter Function.Bijective, ∏ c, X (f c,c) := by
  unfold permanent
  apply sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n))
  · exact fun σ _ => mem_filter.mpr ⟨mem_univ _, σ.bijective⟩
  · intro σ _ τ _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    exact ⟨Equiv.ofBijective f (mem_filter.mp hf).2,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

theorem glynn (K : Type) [Field K] (n : ℕ) :
    ∑ s : Sign n, chi K univ s • (Grad.splitForm (grid K n s)).val =
      (2 : K)^(n-1) • permanent K n := by
  simp only [grid_expand,smul_eq_C_mul,mul_sum,← mul_assoc,← map_mul]
  rw [sum_comm,permanent_maps,sum_filter,mul_sum]
  apply sum_congr rfl
  intro f _
  rw [← sum_mul,← map_sum,glynn_weight]
  split <;> simp

end
end PermPaper4Barriers.Band
