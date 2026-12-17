module
public import PermAllN.Wave93B.Route

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

abbrev Bank := List (List ℕ × ℤ)
abbrev Plan := List (List (ℕ × ℕ))
noncomputable def debit (h : Shape) (rs : List ℕ) (s : List ℕ) (w : ℕ) : ℕ → Bank → Option Bank
  | 0, (t,b)::ts => if path h 0 0 rs s t = true ∧ s.sum+2 = t.sum then some ((t,b-w)::ts) else none
  | k+1, p::ts => (debit h rs s w k ts).map (p :: ·)
  | _, [] => none

noncomputable def send (h : Shape) (rs : List ℕ) (s : List ℕ) : ℤ → List (ℕ × ℕ) → Bank → Option Bank
  | a, [], B => if a ≤ 0 then some B else none
  | a, (k,w)::ps, B => (debit h rs s w k B).bind (send h rs s (a-w) ps)

noncomputable def check (h : Shape) (rs : List ℕ) : Bank → Plan → Bank → Bool
  | [], _, B => B.all fun p => decide (0 ≤ p.2)
  | (s,a)::ss, p::ps, B => match send h rs s a p B with
    | some C => check h rs ss ps C
    | none => false
  | _, _, _ => false

def balance (f : List ℕ → ℚ) (b : Bank) : ℚ := tot b (fun p => (p.2 : ℚ) * f p.1)

@[simp] theorem balance_cons {f : List ℕ → ℚ} {s a b} :
    balance f ((s,a)::b) = (a : ℚ) * f s + balance f b := rfl

variable {f g : List ℕ → ℚ} {h : Shape} {rs s : List ℕ} {a : ℤ} {B C : Bank}
    (hf : ∀ s, 0 ≤ f s) (hg : ∀ t, 0 ≤ g t)
    (hm : ∀ s t, (path h 0 0 rs s t = true ∧ s.sum+2 = t.sum) → f s ≤ g t)

include hm in
theorem debit_sound {w k : ℕ} (he : debit h rs s w k B = some C) :
    (w : ℚ) * f s + balance g C ≤ balance g B := by
  induction k generalizing B C with
  | zero =>
    cases B with
    | nil => simp [debit] at he
    | cons p b =>
      obtain ⟨t,x⟩ := p
      simp only [debit] at he
      split at he
      · rename_i ha
        cases he
        simp only [balance_cons,Int.cast_sub,Int.cast_natCast]
        linarith [mul_le_mul_of_nonneg_left (hm s t ha) (Nat.cast_nonneg (α := ℚ) w)]
      contradiction
  | succ k ih =>
    cases B with
    | nil => simp [debit] at he
    | cons p b =>
      obtain ⟨t,x⟩ := p
      rw [debit,Option.map_eq_some_iff] at he
      obtain ⟨b',he,rfl⟩ := he
      rw [balance_cons,balance_cons,add_left_comm]
      exact add_le_add_right (ih he) _

include hf hm in
theorem send_sound {p} (he : send h rs s a p B = some C) :
    (a : ℚ) * f s + balance g C ≤ balance g B := by
  induction p generalizing B a with
  | nil =>
    simp only [send] at he
    split at he
    · cases he
      exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ‹a ≤ 0›) (hf s))
    contradiction
  | cons p ps ih =>
    obtain ⟨k,w⟩ := p
    rw [send,Option.bind_eq_some_iff] at he
    obtain ⟨b,hb,he⟩ := he
    have hx := ih he
    rw [Int.cast_sub,Int.cast_natCast,sub_mul] at hx
    linarith [debit_sound hm hb]

include hf hg hm in
theorem check_sound {A : Bank} {ps} (he : check h rs A ps B) :
    balance f A ≤ balance g B := by
  induction A generalizing B ps with
  | nil =>
    simp only [check,List.all_eq_true,decide_eq_true_eq] at he
    change (0 : ℚ) ≤ balance g B
    clear hm
    induction B with
    | nil => exact le_rfl
    | cons p B ih =>
      obtain ⟨t,b⟩ := p
      rw [balance_cons]
      simp only [List.forall_mem_cons] at he
      exact add_nonneg (mul_nonneg (by exact_mod_cast he.1) (hg t)) (ih he.2)
  | cons p A ih =>
    obtain ⟨s,a⟩ := p
    cases ps with
    | nil => simp [check] at he
    | cons p ps =>
      rw [check] at he
      split at he
      · rename_i b hb
        rw [balance_cons]
        exact (add_le_add_right (ih he) _).trans (send_sound hf hm hb)
      contradiction

end PermAllN.Wave93B
