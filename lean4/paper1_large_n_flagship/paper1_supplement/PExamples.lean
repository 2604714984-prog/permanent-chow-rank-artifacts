import PermExit1P1.LocalSign
import PermExit1P3C.NumericBase
import PermExit1P3C.EvalBase

/-! Specific assertions from Sections 5, 6, 9 and 16. -/
noncomputable section
namespace Paper1
open Finset

namespace Rectangle
/- Coordinates in the degree-two square-zero layer are ordered
   12, 13, 14, 23, 24, 34, with 12 and 34 the two diagonals. -/
variable {K : Type*} [Field K]
abbrev Layer (K : Type*) := K × K × K × K × K × K
def inJ (x : Layer K) : Prop :=
  ∃ a b c d t : K, x = (t,a,b,c,d,-t)
def avoidOne (x : Layer K) : Prop :=
  x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2.1 = 0
def dropTwo (x : Layer K) : Layer K := (0,x.2.1,x.2.2.1,0,0,x.2.2.2.2.2)

theorem restrict_first (x : Layer K) (hx : inJ x) (ha : avoidOne x) :
    (∃ c d : K, x = (0,0,0,c,d,0)) ∧ dropTwo x = 0 := by
  obtain ⟨a,b,c,d,t,rfl⟩ := hx
  obtain ⟨ht,ha,hb⟩ := ha
  change t = 0 at ht
  change a = 0 at ha
  change b = 0 at hb
  subst t a b
  simp [dropTwo]

theorem project_first (K : Type*) [Field K] :
    let v : Layer K := (1,0,0,0,0,-1)
    inJ v ∧ avoidOne (dropTwo v) ∧ dropTwo v ≠ 0 ∧
      ¬∃ u : Layer K, inJ u ∧ avoidOne u ∧ dropTwo u = dropTwo v := by
  intro v
  have nz : dropTwo v ≠ 0 := by
    intro h
    have q := congrArg (fun x : Layer K => x.2.2.2.2.2) h
    exact neg_ne_zero.mpr one_ne_zero (show (-1:K)=0 from q)
  refine ⟨⟨0,0,0,0,1,rfl⟩,⟨rfl,rfl,rfl⟩,nz,?_⟩
  rintro ⟨u,hu,ha,e⟩
  exact nz (e.symm.trans (restrict_first u hu ha).2)
end Rectangle

open Matrix Perm86.P1
open scoped ComplexOrder MatrixOrder

/-- The paper uses the stronger lower bound I/4, not just positivity. -/
theorem site_quarter {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Triple) :
    (site p e - (1/4 : ℂ) • (1 : Matrix Bool Bool ℂ)).PosSemidef := by
  let u : Bool → ℂ := fun b => if b then signR e.1 else 1
  let v : Bool → ℂ := fun b => if b then Complex.I * (signR e.2.1:ℂ) else 1
  have hdiag (b : Bool) : 3/4 ≤ localDiag p e b := by
    rcases e with ⟨x,y,z⟩
    cases b <;> cases z <;> norm_num [localDiag,signR] <;> linarith [hp.1,hp.2]
  have hd : (diagonal fun b => ((localDiag p e b - 3/4:ℝ):ℂ)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun b => Complex.zero_le_real.mpr
      (sub_nonneg.mpr (hdiag b))
  have h := hd.add (((posSemidef_vecMulVec_self_star u).add
    (posSemidef_vecMulVec_self_star v)).smul (show (0:ℂ) ≤ 1/4 by positivity))
  convert h using 1
  ext a b
  rcases e with ⟨x,y,z⟩
  cases a <;> cases b <;> cases x <;> cases y <;>
    norm_num [site,vecMulVec_apply,u,v,signR,diagonal_apply,Matrix.one_apply,Complex.I_sq] <;> ring

namespace Selection
def mass (q : ℝ) (b : Bool) := if b then q else 1-q
def kept (q : ℝ) (a b : Bool) := if a && b then 0 else mass q a * mass q b

/-- The two flags are independent before conditioning on at most one success. -/
theorem two_flags {q : ℝ} (hq : 0 < q) (h : q < 1) :
    (∑ a : Bool, ∑ b : Bool, kept q a b) = 1-q^2 ∧
    (∑ b : Bool, kept q true b) / (∑ a : Bool, ∑ b : Bool, kept q a b) = q/(1+q) ∧
    q/(1+q) < q ∧ kept q true true = 0 ∧ 0 < kept q true false := by
  have t : (∑ a : Bool, ∑ b : Bool, kept q a b) = 1-q^2 := by
    simp [kept,mass]
    ring
  refine ⟨t,?_,?_,rfl,mul_pos hq (sub_pos.mpr h)⟩
  · rw [t,div_eq_div_iff (by nlinarith : 1-q^2 ≠ 0) (by positivity)]
    simp [kept,mass]
    ring
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith
end Selection

open PermExit1P3C
theorem endpoints_eight :
    endDeg 8 .ordArm = 3 ∧ endDeg 8 .tagArm = 5 ∧
    armSources 8 .ordArm = {1} ∧ armSources 8 .tagArm = {1,3} ∧
    endDim 8 = 56 ∧
    (∑ j ∈ armSources 8 .ordArm, Nat.choose 8 j) +
      (∑ j ∈ armSources 8 .tagArm, Nat.choose 8 j) + endDim 8 = 2^7 := by
  decide

theorem even_midpoint_invalid {n : ℕ} (h : 4 ∣ n) (hn : 4 ≤ n) :
    0 ∈ (range (midR n)).filter (fun j => j % 2 = midR n % 2) ∧
    0 ∉ armSources n .tagArm := by
  have h0 : n % 4 = 0 := Nat.mod_eq_zero_of_dvd h
  have he : endDeg n .tagArm = n/2+1 := by unfold endDeg; rw [h0]; rfl
  constructor
  · apply Finset.mem_filter.mpr
    exact ⟨mem_range.mpr (by unfold midR; omega),by unfold midR; omega⟩
  · intro hm
    have ht := (Finset.mem_filter.mp hm).2
    rw [he] at ht
    omega
end Paper1
