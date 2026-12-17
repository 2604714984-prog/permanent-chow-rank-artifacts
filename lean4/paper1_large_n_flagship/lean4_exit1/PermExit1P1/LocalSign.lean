module

public import PermExit1P1.Modal

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


abbrev Triple := Bool × Bool × Bool
abbrev Signs (N : ℕ) := Fin N → Triple

def signR (b : Bool) : ℝ := if b then 1 else -1

def localDiag (p : ℝ) (e : Triple) (b : Bool) : ℝ :=
  1 + signR e.2.2 * ((if b then 1 else 0) - p)/4

def site (p : ℝ) (e : Triple) : Matrix Bool Bool ℂ :=
  .of fun a b => if a = b then (localDiag p e a:ℂ)
    else ((signR e.1:ℂ) + (if a then Complex.I else -Complex.I)*(signR e.2.1:ℂ))/4

theorem localLower {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Triple) (b : Bool) :
    1/2 ≤ localDiag p e b := by
  rcases e with ⟨x,y,z⟩
  cases b <;> cases z <;> norm_num [localDiag,signR] <;> linarith [hp.1,hp.2]

theorem sitePositive {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Triple) :
    (site p e).PosSemidef := by
  let u : Bool → ℂ := fun b => if b then signR e.1 else 1
  let v : Bool → ℂ := fun b => if b then Complex.I * (signR e.2.1:ℂ) else 1
  have hd : (diagonal fun b => ((localDiag p e b - 1/2:ℝ):ℂ)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun b => Complex.zero_le_real.mpr
      (sub_nonneg.mpr (localLower hp e b))
  have h := hd.add (((posSemidef_vecMulVec_self_star u).add
    (posSemidef_vecMulVec_self_star v)).smul (show (0:ℂ) ≤ 1/4 by positivity))
  convert h using 1
  ext a b
  rcases e with ⟨x,y,z⟩
  cases a <;> cases b <;> cases x <;> cases y <;>
    norm_num [site,vecMulVec_apply,u,v,signR,diagonal_apply,Complex.I_sq] <;> ring

abbrev Letter := Bool × Bool

def recover (r : Letter) (e : Triple) : ℂ :=
  match r with
  | (false,false) => 1
  | (true,false) => 2*((signR e.1:ℂ)-Complex.I*(signR e.2.1:ℂ))
  | (false,true) => 2*((signR e.1:ℂ)+Complex.I*(signR e.2.1:ℂ))
  | (true,true) => 4*(signR e.2.2:ℂ)

def letterOp (p : ℝ) (r : Letter) (a b : Bool) : ℂ :=
  match r with
  | (false,false) => if a = b then 1 else 0
  | (true,false) => if a && !b then 1 else 0
  | (false,true) => if !a && b then 1 else 0
  | (true,true) => if a = b then (if a then 1 else 0) - (p:ℂ) else 0

set_option maxHeartbeats 1500000 in
theorem siteRecovery (p : ℝ) (r : Letter) (a b : Bool) :
    ∑ e : Triple, recover r e * site p e a b = 8*letterOp p r a b := by
  rcases r with ⟨x,y⟩
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,site,localDiag,signR,recover,letterOp,
      Complex.I_sq] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

variable {N : ℕ}

def bit (X : Board N) (i : Fin N) := decide (i ∈ X)

def frame (p : ℝ) (e : Signs N) : Op N :=
  .of fun X Y => ∏ i, site p (e i) (bit X i) (bit Y i)

theorem framePositive {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Signs N) :
    (frame p e).PosSemidef := by
  suffices ∀ s : Finset (Fin N), (Matrix.of fun X Y : Board N =>
      ∏ i ∈ s, site p (e i) (bit X i) (bit Y i)).PosSemidef from this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa [vecMulVec,Pi.star_def] using
      (posSemidef_vecMulVec_self_star (fun _ : Board N => (1:ℂ)))
  | @insert i s hi ih =>
    convert ((sitePositive hp (e i)).submatrix (fun X : Board N => bit X i)).hadamard ih using 1
    ext X Y
    rw [hadamard_apply,submatrix_apply,of_apply,of_apply,prod_insert hi]

end Perm86.P1
