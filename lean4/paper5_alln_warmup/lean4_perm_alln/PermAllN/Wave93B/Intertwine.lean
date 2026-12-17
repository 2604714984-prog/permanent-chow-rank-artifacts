module
public import PermAllN.Wave93B.CostProjection

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Sparse
open Clifford
set_option maxHeartbeats 1600000

variable {K I ι : Type*} [Field K] [Fintype I] [CharZero K]
    {w : I → K} {L : I → Parent K n} {P : Finset I} {j d : ℕ}

variable [DecidableEq ι] (G : Pair K ι n) (e : Fin d ≃ ι) (α β : Fin n → K)

def matQ : OpMatrix K n d :=
  fun u v => ∑ i, ∑ k, (α i * β k * G.R i (G.S k (Pi.single (e v) 1)) (e u)) • atom K i k

omit [Fintype I] in
theorem acts_cell {f : Projection K I n j} {g : Projection K I n (j+1)}
    (hf : Reads L f) (hg : Reads L g) (hj : j<n) (u v : Fin d) {x} (hx : x ∈ W L j) :
    g (oneStep L j (matQ G e α β u v) x) =
    ∑ i, ∑ k, (α i * β k * G.R i (G.S k (Pi.single (e v) 1)) (e u)) • addCell i k (f x) := by
  obtain ⟨D,rfl⟩ := hx
  rw [step_product,hg,hf]
  simp only [matQ,map_sum,map_smul,read_atom hj]

omit [CharZero K] [DecidableEq ι] in
theorem cell_image (i k : Fin n) (x : BoardV K ι n) (p : Box n) (t : ι) :
    (dx G i * dy G k) x (p,t) = G.R i (G.S k (fun u => addCell i k (fun A => x (A,u)) p)) t := by
  change Clifford.fiber (dx G i (dy G k x)) p.1 p.2 t = _
  rw [dx_view,dy_view]
  by_cases hi : i ∈ p.1 <;> by_cases hk : k ∈ p.2 <;>
    simp [addCell,hi,hk,← Pi.zero_def]
  rfl

variable [Fintype ι]

omit [CharZero K] in
theorem basis_eval (i k) (x : ι → K) (t : ι) :
    G.R i (G.S k x) t = ∑ v : Fin d, G.R i (G.S k (Pi.single (e v) 1)) t * x (e v) := by
  have he : x = ∑ v : Fin d, x (e v) • Pi.single (e v) 1 := by
    rw [Equiv.sum_comp e (fun u => x u • Pi.single u (1:K))]
    funext u
    simp [Pi.single_apply,mul_ite]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

omit [CharZero K] in
theorem expanded (x : BoardV K ι n) (p : Box n) (t : ι) :
    doubleOp G α β x (p,t) =
    ∑ i, ∑ k, ∑ v : Fin d, (α i * β k * G.R i (G.S k (Pi.single (e v) 1)) t) *
      addCell i k (fun A => x (A,e v)) p := by
  simp only [doubleOp,blend,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    LinearMap.sum_apply,LinearMap.smul_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,cell_image,
    mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  rw [basis_eval G e]
  simp only [Finset.mul_sum,mul_left_comm]

omit [Fintype I] in
theorem intertwines {f : Projection K I n j} {g : Projection K I n (j+1)}
    (hf : Reads L f) (hg : Reads L g) (hj : j<n) {v} (hv : v ∈ amp d (valley L P j)) :
    extendF e g (matStep L (matQ G e α β) j v) = doubleOp G α β (extendF e f v) := by
  funext ⟨p,t⟩
  rw [expanded G e]
  change g (matStep L _ _ _ (e.symm t)) p = _
  simp only [matStep,pi_apply,LinearMap.sum_apply,comp_apply,proj_apply,map_sum,
    acts_cell G e α β hf hg hj _ _ (hv _).1,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    e.apply_symm_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp [extendF]

end Sparse

end PermAllN.Wave93B
