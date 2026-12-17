module

public import PermExit1P2.HighCut

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}
open Filter
open scoped Topology

variable {b d : ℕ} {c C : ℝ}

theorem High.avoid (hc : 0 < c) (D cut : ℕ) (hl : 1/(cut:ℝ) < c^2/4096) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (n:ℝ)/2 ≤ N → N ≤ n →
      (D:ℝ) ≤ c*N/16 ∧ ((N:ℝ)/cut+D)*N ≤ c^2*N^2/1024 := by
  have f := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [f.eventually (eventually_ge_atTop (32*D/c)),
    f.eventually (eventually_ge_atTop (8192*D/c^2))] with n a v N u _
  have i := (div_le_iff₀ hc).mp a
  have j := (div_le_iff₀ (sq_pos_of_pos hc)).mp v
  have r := mul_le_mul_of_nonneg_left u hc.le
  have s := mul_le_mul_of_nonneg_left u (sq_nonneg c)
  have k := mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α:=ℝ) N)
  rw [← div_eq_mul_one_div] at k
  have e : (N:ℝ)/cut+D ≤ c^2*N/1024 := by
    linarith [mul_nonneg (sq_nonneg c) (Nat.cast_nonneg (α:=ℝ) N)]
  exact ⟨by linarith, (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (N:ℝ))).trans_eq (by ring)⟩

set_option maxHeartbeats 800000 in
theorem highUniform (src : P2NumericInterface) (hb : 3 ≤ b) (hc : c=1/32 ∨ c=sam)
    (hd : oddDegree d) (hC : 0 < C) (x y : ℝ) :
    ∃ w : HighConstants, w.CH = C ∧
      ∀ᶠ n : ℕ in atTop, ∃ H : HighScale src n b c d,
        H.constants = w ∧ H.prefix.drift = driftStar b x y := by
  have hp : 0 < c := by rcases hc with h|h <;> linarith [samHalfRange.1]
  have he : (0:ℝ) < etaZ := by exact_mod_cast src.rationalZ.1
  have ha : 0 < min ((etaZ:ℝ)/8) (c^2/4096) := lt_min (by positivity) (by positivity)
  obtain ⟨cut,f⟩ := exists_nat_gt (1/min ((etaZ:ℝ)/8) (c^2/4096))
  have pc : (0:ℝ)<cut := (by positivity : 0 < 1/min ((etaZ:ℝ)/8) (c^2/4096)).trans f
  have hcut : 1/(cut:ℝ) < min ((etaZ:ℝ)/8) (c^2/4096) :=
    (div_lt_iff₀ pc).mpr (by rw [mul_comm];exact (div_lt_iff₀ ha).mp f)
  obtain ⟨g,j⟩ := lt_min_iff.mp hcut
  let k := 2*((b+1)*d+1)*cut+3
  let D := degreeD b d k
  let A := 4*(D:ℝ)*cut
  let q := stepsJ b d k
  have pq : 0 < q := by unfold q stepsJ k;omega
  have pD : 0 < D := by unfold D degreeD;omega
  have pa : 0 < A := by unfold A;positivity
  let R := ((etaZ:ℝ)/2)^(b+1)*(c^2/(512*(4*A)^2))^k / D.factorial
  have pr : 0 < R := by
    have := Nat.factorial_pos D
    unfold R
    positivity
  let w : HighConstants := ⟨cut,k,C,c*R/64,c*R/128,Iteration.price q⟩
  obtain ⟨N,t⟩ := prefixUniform hb hc x y
  refine ⟨w,rfl,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop src.NZ,Iteration.highRatio q pq,
    High.shortCut C 0 (by norm_num : (0:ℝ)<1/2),High.shortCut C D (by positivity : (0:ℝ)<etaZ/4),
    High.shortCut C (D+1) (by positivity : 0<c^2/(512*(8*A)^2)),High.avoid hp D cut j]
    with n hn hu m v l r z
  obtain ⟨p,hp'⟩ := t n hn
  have size : ∀ t h N, afterCut n t h N C → (n:ℝ)/2 ≤ N := by
    intro t h N hN
    have e : (N:ℝ)+t+h=n := by exact_mod_cast hN.2.2
    have a := v t h N hN
    rw [Nat.cast_zero] at a
    linarith
  refine ⟨⟨p,⟨hd,hu⟩,w,?_,⟨?_,hcut,by change 2*((b+1)*d+1)*cut+2 < k;unfold k;omega⟩,m,
    ⟨hC,fun t h N a => ⟨size t h N a,High.oddBound D cut hd g a (l t h N a)⟩⟩,
    fun t h N a => High.internalBound D A pa a (size t h N a) (r t h N a),z,?_⟩,rfl,hp'⟩
  · change 2*stepsJ b d k = degreeD b d k+b
    rcases hd with h|h <;> rw [h] <;> unfold stepsJ degreeD <;> omega
  · exact_mod_cast (show 0 < cut by exact_mod_cast pc)
  · change 0 < c*R/128 ∧ c*R/128 < c*R/64 ∧ c*R/64 ≤ c*R/64
    exact ⟨by positivity,by linarith [mul_pos hp pr],le_rfl⟩

