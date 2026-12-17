module
public import PermAllN.Wave93.PencilRank

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

open Filter
variable {V P : Type*} [AddCommGroup V] [Module K V] [AddCommGroup P] [Module K P]

def spread (T : P →ₗ[K] Module.End K V) (U : Submodule K V) :=
  ⨆ p, U.map (T p)

def iter (T : P →ₗ[K] Module.End K V) (U : Submodule K V) : ℕ → Submodule K V
  := Nat.rec (motive := fun _ => Submodule K V) U (fun _ X => spread T X)

theorem iter_add (T : P →ₗ[K] Module.End K V) (U : Submodule K V) (s : ℕ) :
    iter T U (s+1) = spread T (iter T U s) := rfl

theorem spread_mem (T : P →ₗ[K] Module.End K V) {U : Submodule K V}
    (p : P) {x : V} (hx : x ∈ U) : T p x ∈ spread T U :=
  Submodule.mem_iSup_of_mem p ⟨x,hx,rfl⟩

theorem iter_mono (T : P →ₗ[K] Module.End K V) {U W : Submodule K V}
    (h : U ≤ W) (s : ℕ) : iter T U s ≤ iter T W s := by
  induction s with
  | zero => exact h
  | succ i ih => exact iSup_mono fun _ => Submodule.map_mono ih

theorem iter_succ (T : P →ₗ[K] Module.End K V) (U : Submodule K V) (s : ℕ) :
    iter T U (s+1) = iter T (spread T U) s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [iter_add,ih]; rfl

variable [CharZero K]

theorem coeff_mem {S : Submodule K V} (r : ℕ) (u : ℕ → V)
    (hu : ∀ t : K, ∑ i ∈ Finset.range (r+2), t^i • u i ∈ S) : u 1 ∈ S := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S),
    Submodule.mem_dualCoannihilator]
  intro f hf
  let p : Polynomial K := ∑ i ∈ Finset.range (r+2),
    Polynomial.C (f (u i)) * Polynomial.X ^ i
  have he : p = 0 := by
    by_contra hn
    obtain ⟨t,ht⟩ := (Polynomial.eventually_cofinite_not_isRoot hn).exists
    apply ht
    have h := (S.mem_dualAnnihilator f).mp hf _ (hu t)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    change p.eval t = 0
    simpa only [p,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,mul_comm] using h
  have h := congrArg (fun z : Polynomial K => z.coeff 1) he
  simpa [p,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
    mul_ite,show 1 < r+2 by omega] using h

theorem polar_step (S : Submodule K V) (x : V) (A B : Module.End K V) (s : ℕ)
    (hc : Commute A B) (h : ∀ t : K, ((t • A + B)^(s+1)) x ∈ S) :
    A ((B^s) x) ∈ S := by
  let u := fun i => ((s+1).choose i : K) • (A^i) ((B^(s+1-i)) x)
  have hu : u 1 ∈ S := by
    apply coeff_mem s u
    intro t
    have c : Commute (t • A) B := hc.smul_left t
    have he := h t
    rw [c.add_pow] at he
    simp only [smul_pow,← Nat.cast_smul_eq_nsmul K,natCast_apply_eq_smul,map_smul,
      LinearMap.sum_apply,LinearMap.smul_apply,mul_apply_eq_comp] at he
    have e (i : ℕ) : t^i • u i =
        ((s+1).choose i : K) • t^i • (A^i) ((B^(s+1-i)) x) := smul_comm _ _ _
    simp_rw [e]
    exact he
  have hn : ((s:K)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  simp only [u,Nat.choose_one_right,Nat.cast_add,Nat.cast_one,pow_one,
    Nat.add_sub_cancel] at hu
  simpa only [inv_smul_smul₀ hn] using S.smul_mem ((s:K)+1)⁻¹ hu

theorem polarize (T : P →ₗ[K] Module.End K V) (hc : ∀ a b, Commute (T a) (T b))
    (U S : Submodule K V) (s : ℕ) (h : ∀ r x, x ∈ U → (T r ^ s) x ∈ S) :
    iter T U s ≤ S := by
  induction s generalizing S with
  | zero => exact fun x hx => h 0 x hx
  | succ s ih =>
    apply iSup_le
    intro p
    apply Submodule.map_le_iff_le_comap.mpr
    apply ih
    intro r x hx
    apply polar_step S x _ _ s (hc p r)
    intro t
    simpa only [map_add,map_smul] using h (t • p + r) x hx

end PermAllN.Wave93
