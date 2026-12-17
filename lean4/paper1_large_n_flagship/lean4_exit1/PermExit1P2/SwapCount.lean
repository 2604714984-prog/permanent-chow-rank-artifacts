module

public import PermExit1P2.SwapFlux

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Swap

variable {n k l : ℕ} {U S T : Flags n} {D : Finset (Flags n)} {i : Fin n}

theorem Full.crossSum (h : Full D U k l) (f : Flags n → ℝ) :
    ∑ i ∈ U, flux (inside D i) (outside D i) f = flux D D f := by
  have a := countPairs D U f (fun i S => i ∈ S) (fun i S => i ∉ S) 1 (by
    intro S hs T ht g
    have e : U.filter (fun i => i ∈ S ∧ i ∉ T) = S \ T := by
      ext i
      rw [mem_filter,mem_sdiff]
      exact and_iff_right_of_imp (fun a => h.agree S hs T ht (mem_sdiff.mpr a))
    rw [e,g.1])
  simpa only [inside,outside,Nat.cast_one,one_mul] using a

theorem Full.inSum (h : Full D U k l) (f : Flags n → ℝ) :
    ∑ i ∈ U, flux (inside D i) (inside D i) f = ↑(k-1:ℕ)*flux D D f := by
  apply countPairs D U f (fun i S => i ∈ S) (fun i S => i ∈ S)
  intro S hs T ht g
  have a : S \ T ⊆ S ∩ U := fun i hi => mem_inter.mpr
    ⟨(mem_sdiff.mp hi).1,h.agree _ hs _ ht hi⟩
  rw [show U.filter (fun i => i ∈ S ∧ i ∈ T) = (S ∩ U) \ (S \ T) by
    ext;simp;tauto,card_sdiff_of_subset a,(h.count S hs).1,g.1]

theorem Full.outSum (h : Full D U k l) (f : Flags n → ℝ) :
    ∑ i ∈ U, flux (outside D i) (outside D i) f = ↑(l-1:ℕ)*flux D D f := by
  apply countPairs D U f (fun i S => i ∉ S) (fun i S => i ∉ S)
  intro S hs T ht g
  have a : T \ S ⊆ U \ S := fun i hi => mem_sdiff.mpr
    ⟨h.agree _ ht _ hs hi,(mem_sdiff.mp hi).2⟩
  rw [show U.filter (fun i => i ∉ S ∧ i ∉ T) = (U \ S) \ (T \ S) by
    ext;simp;tauto,card_sdiff_of_subset a,(h.count S hs).2,g.2]

def phi (x : ℝ) := x*log (1/x)

def entropy (D : Finset (Flags n)) (f : Flags n → ℝ) :=
  D.card*phi (volume D f/D.card)

theorem phiZero : phi 0 = 0 := by simp [phi]

theorem phiOne : phi 1 = 0 := by simp [phi]

theorem gapLink (x y : ℝ) (hy : 0 < y) :
    phi x+x*log (x/y) = -x*log y := by
  by_cases h : x=0
  · simp [h,phiZero]
  rw [phi,Real.log_div h hy.ne',one_div,log_inv]
  ring

theorem phiMix {p a d : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    phi (mixMean p a d) ≤ p*phi a+(1-p)*phi d+|a-d| := by
  have h := hp.1
  have l := sub_nonneg.mpr hp.2
  let y := mixMean p a d
  have q : 0 ≤ y := add_nonneg (mul_nonneg h ha) (mul_nonneg l hd)
  rcases q.eq_or_lt with z|z
  · have u : p*a = 0 := by unfold y mixMean at z;linarith [mul_nonneg h ha,mul_nonneg l hd]
    have v : (1-p)*d = 0 := by unfold y mixMean at z;linarith [u]
    change phi y ≤ _
    rw [← z,phiZero,phi,phi,← mul_assoc,← mul_assoc,u,v]
    simp
  have e : phi y = -y*log y := by rw [phi,one_div,log_inv];ring
  have f := entropyGap hp ha hd z
  change phi y ≤ _
  rw [e]
  have t := congrArg (fun t => t*log y) (show y=p*a+(1-p)*d from rfl)
  change p*(a*log (a/y))+(1-p)*(d*log (d/y)) ≤ |a-d| at f
  linarith only [t,f,congrArg (p*·) (gapLink a y z),congrArg ((1-p)*·) (gapLink d y z)]

