module

public import PermExit1.F4Compare

set_option maxHeartbeats 480000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable [CharZero K] {L : ι → Parent K n} {n3 : 3 ≤ n} {D : Finset ι}

theorem Alignment.row_sign (A : Alignment L n3 D) (sp : Span L n3 D) (a : Fin n) :
    ∃ d : Kˣ, ∃ σ : D → Bool, ∀ i b, A.proj i a b =
      ((d : K) * (if σ i then 1 else -1)) • A.u b := by
  by_cases ha : a = A.a
  · exact ⟨1,fun _ => true,fun i b => by
      subst a; simp;exact funext (A.base_proj i b)⟩
  obtain ⟨t,i,ht,he,_⟩ := A.vary sp a ha
  have ref (k : D) := F4_T.T.reference n3 A.u (A.proj A.ref a) (t i) (t k) ht (by
    rintro b c bc _ (rfl|rfl)
    · rw [← he,← he]; exact A.symSame _ _ _ _ _ bc
    · rw [← he,← he]; exact A.symSame _ _ _ _ _ bc)
  let d := Units.mk0 (-t i / 2) (div_ne_zero (neg_ne_zero.mpr ht) (by norm_num))
  classical
  refine ⟨d,fun k => decide (t k = 0),fun k b => ?_⟩
  have hb : A.proj A.ref a b = (-t i / 2) • A.u b := by
    apply smul_right_injective (Fin n → K) (by norm_num : (2 : K) ≠ 0)
    dsimp only
    rw [(ref i).1 b,smul_smul,mul_div_cancel₀ _ (by norm_num : (2 : K) ≠ 0)]
  rw [he,hb,← add_smul]
  congr 1
  rcases (ref k).2.2 with h|h
  · simp [h,d]
  · simp [h,ht,d];ring

theorem Alignment.lines (A : Alignment L n3 D) (sp : Span L n3 D) : Line L D := by
  obtain ⟨a,ha,_⟩ := F4_T.T.spare n3 A.a A.a
  obtain ⟨_,_,_,_,π,r,hr⟩ := A.vary sp a ha
  choose d σ hd using A.row_sign sp
  let z : Fin n := ⟨0,by omega⟩
  let s := fun i : D => (⟨fun a => decide (σ a i = σ z i),fun j hj => by
    rw [show j = z from Fin.ext hj];simp⟩ : SigmaN n)
  let u := fun i : D => if σ z i then (1 : Kˣ) else -1
  have hs (i : D) (b) : (u i : K) * rowSign K (s i) b = if σ b i then 1 else -1 := by
    cases e : σ z i <;> cases h : σ b i <;> simp [u,s,rowSign,e,h]
  apply assemble L D A.o d
  intro i
  refine ⟨s i,π.symm.trans (A.π i),fun j => A.r i (π.symm j) * r (π.symm j) * u i,fun j => ?_⟩
  rw [← map_smul]
  congr 1
  funext g
  obtain ⟨b,k,rfl⟩ := pos_surj A.o g
  let l := π.symm j
  have he := congrFun (hd b i l) k
  rw [Alignment.proj,Alignment.slot,Pi.smul_apply,smul_eq_mul,Pi.smul_apply,smul_eq_mul,
    hr,show π l = j from π.apply_symm_apply j,← hs] at he
  have hc := congrArg ((A.r i l : K) * ·) he
  rw [mul_inv_cancel_left₀ (A.r i l).ne_zero] at hc
  simp only [Equiv.trans_apply,Pi.smul_apply,smul_eq_mul,sign_entry,Units.val_mul]
  rw [hc]
  split <;> ring

end PermExit1.F4_0

namespace PermExit1.F4_T.T
open PermExit1.F4_0
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {ι : Type*}

theorem linesD (L : ι → Parent K n) (n3 : 3 ≤ n) (nz : ∀ i t, L i t ≠ 0)
    (D : Finset ι) (full : Full L n3 D) (sp : Span L n3 D) (same : Same L n3 D) :
    Line L D := by
  obtain ⟨A,_,_⟩ := rowDual L n3 nz D full same sp
  exact A.lines sp

end PermExit1.F4_T.T
