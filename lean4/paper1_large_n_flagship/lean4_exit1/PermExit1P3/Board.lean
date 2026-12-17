module

public import PermExit1P3.Mass
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
noncomputable section
namespace PermExit1P3

theorem deleteFive {n p : ℕ} (hn : 1000 ≤ n) (hp : 2*p ≤ n) (i : ℕ) (hi : i ≤ 5) :
    48^i * n.choose p ≤ 100^i * (n-i).choose p := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := ih (by omega)
    have e := Nat.choose_mul_succ_eq (n-(i+1)) p
    rw [show n-(i+1)+1=n-i by omega] at e
    have s : 48 * (n-i).choose p ≤ 100*(n-(i+1)).choose p := by
      apply le_of_mul_le_mul_right _ (show 0 < n-i by omega)
      have k : 48*(n-i) ≤ 100*(n-i-p) := by omega
      nlinarith only [congrArg (fun x : ℕ => 100*x) e,
        Nat.mul_le_mul_left ((n-i).choose p) k]
    rw [pow_succ,pow_succ]
    calc
      _ = 48*(48^i*n.choose p) := by ring
      _ ≤ 48*(100^i*(n-i).choose p) := Nat.mul_le_mul_left _ h
      _ = 100^i*(48*(n-i).choose p) := by ring
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ s

theorem centralChange {n p : ℕ} (hn : 1000 ≤ n) (hp : n ≤ 2*p+6) :
    3*n.choose (p+1) ≤ 4*n.choose p := by
  have e := Nat.choose_succ_right_eq n p
  apply le_of_mul_le_mul_right _ (show 0 < p+1 by omega)
  have h : 3*(n-p) ≤ 4*(p+1) := by omega
  nlinarith only [congrArg (fun x : ℕ => 3*x) e,Nat.mul_le_mul_left (n.choose p) h]

theorem nearBoard {n p l : ℕ} (hn : 1000 ≤ n) (hl : p+2=l)
    (hp : 2*p+3 ≤ n) (hm : n ≤ 2*p+5) : BoardScale n p l := by
  have h0 : 0 < n.choose p := Nat.choose_pos (by omega)
  have h5 := deleteFive hn (by omega : 2*p ≤ n) 5 le_rfl
  have h3 := deleteFive hn (by omega : 2*(p-1) ≤ n) 3 (by decide)
  have hs := Nat.sqrt_le' n
  have hs' : Nat.sqrt n+1 ≤ n/8 := by
    have h : Nat.sqrt n < n/8 := Nat.sqrt_lt'.mpr (by
      have h1 : 125 ≤ n/8 := by omega
      have h2 : n < 8*(n/8)+8 := by omega
      nlinarith)
    omega
  have hm' := centralChange hn (by omega : n ≤ 2*p+6)
  refine ⟨⟨hl,by omega,by omega⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro g hg
    simp at hg
    have a := Nat.choose_le_choose (p-1) (by omega : n-3 ≤ n-g)
    have c : n.choose p ≤ 2*n.choose (p-1) := by
      have e := Nat.choose_succ_right_eq n (p-1)
      rw [show p-1+1=p by omega] at e
      apply le_of_mul_le_mul_right _ (show 0 < p by omega)
      nlinarith only [e,Nat.mul_le_mul_left (n.choose (p-1)) (by omega : n-(p-1) ≤ 2*p)]
    omega
  · intro e he
    simp at he
    have a := Nat.choose_le_choose p (by omega : n-5 ≤ n-e)
    omega
  · constructor <;> apply Nat.sqrt_lt'.mp <;> omega
  · exact ⟨Nat.lt_succ_sqrt' n,by nlinarith,by omega⟩
  · intro i hi; omega
  · subst l
    have a := centralChange hn (by omega : n ≤ 2*(p+1)+6)
    rw [show p+1+1=p+2 by omega] at a
    have b := Nat.choose_le_succ_of_lt_half_left (by omega : p < n/2)
    have c : n.choose (p+1) ≤ n.choose (p+2) := by
      by_cases h : p+1 < n/2
      · exact Nat.choose_le_succ_of_lt_half_left h
      by_cases h' : n=2*p+3
      · exact le_of_eq (Nat.choose_symm_of_eq_add (by omega))
      · omega
    omega
  · have h1 : 1 ≤ n^4 := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ n^11 := Nat.one_le_pow _ _ (by omega)
    have h3' : 1100 ≤ n^16 := by
      exact le_trans (by decide : 1100 ≤ 1000^16) (Nat.pow_le_pow_left hn _)
    calc
      _ ≤ 100*n^5*(11*n^11) := by
        apply Nat.mul_le_mul_left
        nlinarith [Nat.mul_le_mul_left (4*n^7) h1]
      _ = 1100*n^16 := by ring
      _ ≤ n^16*n^16 := Nat.mul_le_mul_right _ h3'
      _ = _ := by ring

end PermExit1P3
