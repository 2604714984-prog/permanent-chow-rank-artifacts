module
public import PermAllN.Wave93B.Flow

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

noncomputable def delta (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, x => f x
  | k+1, x => delta f k (x+1) - delta f k x

def Deg (f : ℕ → ℤ) (d : ℕ) := ∀ x, delta f (d+1) x = 0

variable {f g : ℕ → ℤ} {a b : ℕ}

theorem Deg.mono (hf : Deg f a) (h : a ≤ b) : Deg f b := by
  induction b, h using Nat.le_induction with
  | base => exact hf
  | succ b _ ih => intro x; rw [delta,ih,ih,sub_self]

theorem Deg.add (hf : Deg f a) (hg : Deg g a) : Deg (fun x => f x + g x) a := by
  have e (k x) : delta (fun z => f z + g z) k x = delta f k x + delta g k x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => simp only [delta,ih];ring
  intro x
  rw [e,hf,hg,add_zero]

theorem Deg.shift (hf : Deg f a) : Deg (fun x => f (x+1)) a := by
  have e (k x) : delta (fun z => f (z+1)) k x = delta f k (x+1) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [delta,ih,ih,← delta]
  intro x
  rw [e,hf]

theorem Deg.smul (hf : Deg f a) (c : ℤ) : Deg (fun x => c * f x) a := by
  have e (k x) : delta (fun z => c * f z) k x = c * delta f k x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [delta,ih,ih,← mul_sub,← delta]
  intro x
  rw [e,hf,mul_zero]

theorem Deg.step : Deg f (a+1) ↔ Deg (fun x => f (x+1) - f x) a := by
  have e (k x) : delta (fun z => f (z+1) - f z) k x = delta f (k+1) x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [delta,ih,ih,← delta]
  simp only [Deg,e]

theorem Deg.const (hf : Deg f 0) : f = fun _ => f 0 := by
  funext x
  induction x with
  | zero => rfl
  | succ x ih => exact (sub_eq_zero.mp (hf x)).trans ih

theorem Deg.mul (hf : Deg f a) (hg : Deg g b) : Deg (fun x => f x * g x) (a+b) := by
  induction a generalizing f b g with
  | zero => rw [hf.const,zero_add]; exact hg.smul _
  | succ a ih =>
    induction b generalizing g with
    | zero =>
      rw [hg.const,add_zero]
      simpa only [mul_comm (g 0)] using hf.smul (g 0)
    | succ b ih' =>
      apply Deg.step.mpr
      have h₁ := ih (Deg.step.mp hf) hg.shift
      have h₂ := ih' (Deg.step.mp hg)
      rw [show a+(b+1) = a+1+b by omega] at h₁
      convert h₁.add h₂ using 1
      funext x
      ring

theorem degree_choose (m k : ℕ) : Deg (fun x => ((m+x).choose k : ℤ)) k := by
  induction k with
  | zero => intro x; simp [delta]
  | succ k ih =>
    apply Deg.step.mpr
    convert ih using 1
    funext x
    rw [← add_assoc,Nat.choose, Nat.cast_add]
    ring

theorem degree_mass {m d : ℕ} {rs : List ℕ} (hm : d+rs.sum ≤ m) {s j}
    (hs : s ∈ patterns rs j) : Deg (fun x => (mass (m+x) d rs s : ℤ)) j := by
  induction rs generalizing d s j with
  | nil =>
    simp [patterns] at hs
    subst s
    convert degree_choose (m-d) j using 1
    funext x
    rw [mass,show m+x-d=m-d+x by simp at hm;omega]
  | cons r rs ih =>
    rw [List.sum_cons] at hm
    simp only [patterns,List.mem_flatMap,List.mem_map] at hs
    obtain ⟨i,_,t,ht,rfl⟩ := hs
    simp only [mass,Nat.cast_mul]
    exact ((ih (d := d+r) (by omega) ht).smul _).mono (Nat.sub_le ..)

def charge (a b k n : ℕ) : ℤ := (a : ℤ) * n.choose k - b

theorem degree_charge (m a b k : ℕ) : Deg (fun x => charge a b k (m+x)) k := by
  unfold charge
  simp only [sub_eq_add_neg]
  exact ((degree_choose m k).smul _).add
    ((show Deg (fun _ => -(b : ℤ)) 0 by intro x;simp [delta]).mono (Nat.zero_le _))

def ledger (rs : List ℕ) (j : ℕ) (p : ℕ → ℤ) (k x : ℕ) : Bank :=
  (patterns rs j).map fun s => (s,delta (fun z => p z * mass (n := z) 0 rs s) k x)

theorem ledger_step (rs : List ℕ) (j : ℕ) (p : ℕ → ℤ) (k x : ℕ) (f : List ℕ → ℚ) :
    balance f (ledger rs j p k (x+1)) =
    balance f (ledger rs j p k x) + balance f (ledger rs j p (k+1) x) := by
  unfold ledger
  generalize patterns rs j = l
  induction l with
  | nil => simp [balance,tot]
  | cons s l ih =>
    simp only [List.map_cons,balance_cons,ih]
    simp only [delta]
    push_cast
    ring

theorem ledger_zero (rs : List ℕ) (j : ℕ) (p : ℕ → ℤ) (k x : ℕ) (f : List ℕ → ℚ)
    (he : ∀ s ∈ patterns rs j, delta (fun z => p z * mass z 0 rs s) k x = 0) :
    balance f (ledger rs j p k x) = 0 := by
  unfold ledger
  generalize patterns rs j = l at *
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [List.forall_mem_cons] at he
    simp only [List.map_cons,balance_cons,he.1,ih he.2,Int.cast_zero,zero_mul,zero_add]

theorem ledger_end {m j u v r : ℕ} {rs : List ℕ} (hm : rs.sum ≤ m) (d : ℕ) (hd : r+j=d)
    (f : List ℕ → ℚ) (x : ℕ) (hx : m ≤ x) :
    balance f (ledger rs j (charge u v r) (d+1) x) = 0 := by
  apply ledger_zero
  intro s hs
  have h := (degree_charge m u v r).mul (degree_mass (m := m) (d := 0) (by omega : 0+rs.sum ≤ m) hs)
  rw [hd] at h
  have e (k i) : delta (fun z => charge u v r (m+z) * mass (m+z) 0 rs s) k i =
      delta (fun z => charge u v r z * mass z 0 rs s) k (m+i) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [delta,ih,ih,← add_assoc,← delta]
  specialize h (x-m)
  rwa [e,Nat.add_sub_of_le hx] at h

end PermAllN.Wave93B
