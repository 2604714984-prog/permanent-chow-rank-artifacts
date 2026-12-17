module

public import PermExit1P2.ReturnScale

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule



variable {src : P2NumericInterface} {a ξ C : ℝ}

def JohnsonNumbers (s : P2NumericInterface) : Prop :=
  ∀ (k : ℕ) (x K : ℝ), 0 < x → x ≤ 1/2 → 0 < K →
    0 < (s.johnsonTriple k x K).1 ∧ 0 < (s.johnsonTriple k x K).2.1 ∧
    3 ≤ (s.johnsonTriple k x K).2.2

theorem zeroJohnsonObstruction (s : P2NumericInterface) (n : ℕ) :
    IsEmpty (FourScale {s with johnsonTriple := fun _ _ _ => (0,0,0)} n a ξ C) := by
  refine ⟨fun f => ?_⟩
  exact lt_irrefl (0:ℝ) f.johnson.2.2.2.2

theorem fourRoom {m u : ℕ} (ha : 0 < a) (hb : a < 1/100)
    (hl : 128 ≤ a*m) (hu : |(u:ℝ)-m/2| ≤ a*m/32) :
    0 < u ∧ u+3 ≤ m ∧ 1/3 ≤ (u:ℝ)/m ∧ (u:ℝ)/m ≤ 2/3 ∧ 1 ≤ ⌊a*m/32⌋₊ ∧
    2*|(u:ℝ)-m/2|+⌊a*m/32⌋₊+10 < a*m/4 := by
  have h := mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg (α:=ℝ) m)
  have hm : (0:ℝ) < m := by linarith
  obtain ⟨l,r⟩ := abs_le.mp hu
  refine ⟨?_,?_,(le_div_iff₀ hm).mpr (by linarith),(div_le_iff₀ hm).mpr (by linarith),?_,?_⟩
  · exact_mod_cast (show (0:ℝ) < u by linarith)
  · exact_mod_cast (show (u:ℝ)+3 ≤ m by linarith)
  · exact (Nat.le_floor_iff (by positivity : 0 ≤ a*m/32)).mpr (by push_cast;linarith)
  · linarith [Nat.floor_le (by positivity : 0 ≤ a*m/32)]

theorem fourUniform (hj : JohnsonNumbers src)
    (hx : 0 < ξ) (hx' : ξ ≤ 1/2) (ha : 0 < a) (ha' : a < 1/100) (hc : 0 < C)
    (K M : ℝ) (hk : 0 < K) (hm : 1 ≤ M) :
    ∃ c : FourConstants, c.K = K ∧ c.mix = M ∧
    ∃ N : ℕ, ∀ n ≥ N, ∃ f : FourScale src n a ξ C, f.constants = c := by
  have ht : 0 < ξ*(1-ξ)/2 := by
    have : 0 < 1-ξ := by linarith
    positivity
  obtain ⟨k,dk⟩ := exists_nat_gt (2*K/(ξ*(1-ξ)/2))
  obtain ⟨h₁,h₂,h₃⟩ := hj k ξ K hx hx' hk
  let v := (src.johnsonTriple k ξ K).2.1
  have hv : 0 < v := h₂
  have hm' : 0 < M := by linarith
  let c : FourConstants := ⟨k,K,M,v,v/(16*M)⟩
  obtain ⟨N,dn⟩ := exists_nat_gt (max (256/a) (2*M/(v/16)))
  refine ⟨c,rfl,rfl,max N (2*(src.johnsonTriple k ξ K).2.2),fun n hn => ?_⟩
  obtain ⟨hn',hn''⟩ := max_le_iff.mp hn
  obtain ⟨t,q⟩ := max_lt_iff.mp (dn.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn'))
  have pn : (0:ℝ) < n := lt_trans (by positivity) t
  refine ⟨⟨⟨hx,hx',ha,ha',hc⟩,c,⟨hk,?_⟩,⟨rfl,h₃,hn'',h₂,h₁⟩,?_,
    ⟨hm,?_,show 0 < v/(16*M) by positivity,le_rfl⟩⟩,rfl⟩
  · change 2*K/((k:ℝ)+1) < _
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ ht).mp dk]
  · intro m hl _ u hu
    apply fourRoom ha ha' _ hu
    have h : (n:ℝ) ≤ 2*m := by exact_mod_cast hl
    linarith only [(div_lt_iff₀ ha).mp t,mul_le_mul_of_nonneg_left h ha.le]
  · exact (div_lt_iff₀ pn).mpr (by linarith only [(div_lt_iff₀ (by positivity : 0 < v/16)).mp q])

