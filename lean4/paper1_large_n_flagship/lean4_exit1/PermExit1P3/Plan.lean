module

public import PermExit1P3.Discount

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real

def sampleRate : ℝ := 1 / 2^16001
def cThree := (sampleRate / 2)^2 / 16

structure TraceSpec where
  pair : ℝ → ℝ × ℕ
  positive : ∀ x, 0 < x → 0 < (pair x).1
  valid : ℝ → ℝ → ℕ → Prop
  trace : ∀ x, 0 < x → valid x (pair x).1 (pair x).2

structure Quadratic (T : TraceSpec) where
  L₀ : ℝ
  gamma : ℝ
  C₂ : ℝ
  E : ℝ
  N₂ : ℕ
  interior : 8/cThree < L₀ ∧ 0 < gamma ∧
    gamma < min (cThree/32) (cThree/(16*(16*L₀)^2))
  tied : (C₂,N₂) = T.pair (gamma/2)
  trace : T.valid (gamma/2) C₂ N₂
  cost : 0 < C₂ ∧ 8*C₂ ≤ E

theorem quadraticEnd (T : TraceSpec) : Nonempty (Quadratic T) := by
  have h : 0 < cThree := by unfold cThree sampleRate; positivity
  let L := 8/cThree+1
  have hL : 0 < L := by unfold L; positivity
  let m := min (cThree/32) (cThree/(16*(16*L)^2))
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  let g := m/2
  have hg : 0 < g/2 := by unfold g; positivity
  let c := T.pair (g/2)
  exact ⟨⟨L,g,c.1,8*c.1,c.2,⟨lt_add_one _,half_pos hm,half_lt_self hm⟩,
    rfl,T.trace _ hg,T.positive _ hg,le_rfl⟩⟩

variable {F : FixedSpec} {J : FourSpec F} {T : TraceSpec}

structure EndPlan {F : FixedSpec} (J : FourSpec F) (T : TraceSpec) where
  base : ThreeStepPlan J
  quad : Quadratic T
  L : ℕ
  lam : ℝ
  z : ℝ
  order : 1 ≤ L ∧ 1/3 < lam ∧ lam < 1/2 ∧ 0 < z ∧ z ≤ 1
  margin : loss base.read quad.E L lam z < base.c₀/3

def chooseEnd (J : FourSpec F) (T : TraceSpec) :
    {e : EndPlan J T // e.base = (scale3 J).val ∧ e.quad = Classical.choice (quadraticEnd T)} := by
  let q := Classical.choice (quadraticEnd T)
  have h := scale4 (scale3 J).val q.E (by linarith [q.cost.1, q.cost.2])
  have a := h.choose_spec.2
  have b := a.choose_spec.2.2
  exact ⟨⟨(scale3 J).val,q,h.choose,a.choose,b.choose,
    ⟨h.choose_spec.1,a.choose_spec.1,a.choose_spec.2.1,b.choose_spec.1,b.choose_spec.2.1⟩,
    b.choose_spec.2.2⟩,rfl,rfl⟩

structure Rates (e : EndPlan J T) where
  raised : ℝ
  rho : ℝ
  order : e.lam < raised ∧ raised < 1/2 ∧ 0 < rho ∧
    e.lam + (1-e.lam)*rho < raised

def raiseRate (e : EndPlan J T) : Rates e := by
  have l := e.order.2.1
  have h := e.order.2.2.1
  refine ⟨(e.lam+1/2)/2, (1/2-e.lam)/4, by linarith, by linarith, by linarith, by nlinarith⟩

structure TreeSpec (e : EndPlan J T) where
  opening : ℕ
  op : 1 ≤ opening
  tree : ℕ → ℕ → FixedDegreePlan F (e.L+3) → Rates e → Prop
  ready : ∀ long : FixedDegreePlan F (e.L+3), ∀ rates : Rates e,
    ∃ N, ∀ n ≥ N, tree n opening long rates

structure TreeScale {e : EndPlan J T} (S : TreeSpec e) (n : ℕ) where
  long : FixedDegreePlan F (e.L+3)
  rates : Rates e
  valid : S.tree n S.opening long rates
  sample : 1 ≤ ⌊sampleRate*n⌋₊
  discount : ∀ b ∈ ({3,e.L+3} : Finset ℕ), let c := F.caps b
    1/2 ≤ ((1 + drift b c.d₃ c.d₅ / n)^(S.opening + ⌊(n:ℝ)^(17/20:ℝ)⌋₊))⁻¹

structure Schedule {e : EndPlan J T} (S : TreeSpec e) where
  N : ℕ
  large : 3 ≤ N ∧ e.base.N ≤ N
  tree : ∀ n ≥ N, TreeScale S n
  same : ∀ n hn, (tree n hn).long = (scale2 F (e.L+3) (by omega)).val ∧
    (tree n hn).rates = raiseRate e ∧ (tree n hn).long.N ≤ n

def scale5 (e : EndPlan J T) (_same : e = (chooseEnd J T).val) (S : TreeSpec e) :
    Schedule S := by
  let b := (scale2 F (e.L+3) (by omega)).val
  have h := S.ready b (raiseRate e)
  have hp : 0 < sampleRate := by unfold sampleRate; positivity
  have t := exists_nat_gt (1/sampleRate)
  have d₃ := eventualDiscount 3 S.opening (F.caps 3)
  have dL := eventualDiscount (e.L+3) S.opening (F.caps (e.L+3))
  let N := max (max (max 3 e.base.N) (max h.choose b.N))
    (max t.choose (max d₃.choose dL.choose))
  have hm : max 3 e.base.N ≤ N := le_max_of_le_left (le_max_left ..)
  have hn : max h.choose b.N ≤ N := le_max_of_le_left (le_max_right ..)
  have a := fun n (l : N ≤ n) => h.choose_spec n ((le_max_left ..).trans (hn.trans l))
  have sample (n : ℕ) (l : N ≤ n) : 1 ≤ ⌊sampleRate*n⌋₊ := by
    have k : t.choose ≤ n := le_trans (le_max_of_le_right (le_max_left ..)) l
    have r := t.choose_spec.trans_le (show (t.choose:ℝ) ≤ n by exact_mod_cast k)
    exact (Nat.one_le_floor_iff _).mpr (by linarith [(div_lt_iff₀ hp).mp r])
  refine ⟨N,max_le_iff.mp hm,fun n l =>
    ⟨b,raiseRate e,a n l,sample n l,?_⟩,
    fun _ l => ⟨rfl,rfl,(le_max_right ..).trans (hn.trans l)⟩⟩
  have large : max d₃.choose dL.choose ≤ n := le_trans (le_max_of_le_right (le_max_right ..)) l
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl
  · exact d₃.choose_spec n ((le_max_left ..).trans large)
  · exact dL.choose_spec n ((le_max_right ..).trans large)

structure ReturnSpec {e : EndPlan J T} {S : TreeSpec e} (q : Schedule S) where
  selection : ℕ → ℝ
  residual : ℕ → ℝ
  verified : ∀ n, TreeScale S n → ℝ → ℝ → Prop
  ready : ∃ N ≥ q.N, ∀ n (_hn : N ≤ n), ∀ h : q.N ≤ n,
    verified n (q.tree n h) (selection n) (residual n)
  selectLimit : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, 0 ≤ selection n ∧ selection n < ε
  returnLimit : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, 0 ≤ residual n ∧ residual n < ε

structure P3UpstreamInterface where
  fixed : FixedSpec
  four : FourSpec fixed
  trace : TraceSpec
  trees : TreeSpec (chooseEnd four trace).val
  returns : ReturnSpec (scale5 _ rfl trees)

def P3UpstreamInterface.finish (U : P3UpstreamInterface) := (chooseEnd U.four U.trace).val
def P3UpstreamInterface.schedule (U : P3UpstreamInterface) := scale5 U.finish rfl U.trees

structure NumericPlan (U : P3UpstreamInterface) where
  N : ℕ
  base : U.schedule.N ≤ N
  valid : ∀ n ≥ N, ∀ h : U.schedule.N ≤ n, U.returns.verified n (U.schedule.tree n h)
    (U.returns.selection n) (U.returns.residual n)
  limit : ∀ ε : ℝ, 0 < ε → ∃ M ≥ N, ∀ n ≥ M,
    0 ≤ U.returns.selection n + U.returns.residual n ∧
    U.returns.selection n + U.returns.residual n < ε

variable {U : P3UpstreamInterface}

def NumericPlan.remainder (p : NumericPlan U) (n : ℕ) : ℝ :=
  if p.N ≤ n then U.returns.selection n + U.returns.residual n else 0

structure LocalNumeric (p : NumericPlan U) (n : ℕ) : Prop where
  large : p.N ≤ n
  margin : |p.remainder n| < U.finish.base.c₀/6
  room : 1/U.finish.base.c₀ < n
  reflection : ∀ s : ℕ, s+2 ≤ n → |(s:ℝ)-n/2| ≤ 4*(n:ℝ)^(3/4:ℝ)+2 →
    |((n-s-2:ℕ):ℝ)-n/2| ≤ 4*(n:ℝ)^(3/4:ℝ)+4

def scale6 (U : P3UpstreamInterface) :
    {p : NumericPlan U // ∃ N ≥ 3, ∀ n ≥ N, LocalNumeric p n} := by
  let H := U.returns
  let N := H.ready.choose
  have base : U.schedule.N ≤ N := H.ready.choose_spec.1
  have lim : ∀ ε : ℝ, 0 < ε → ∃ M ≥ N, ∀ n ≥ M,
      0 ≤ H.selection n + H.residual n ∧ H.selection n + H.residual n < ε := by
    intro ε he
    obtain ⟨a,ha⟩ := H.selectLimit _ (half_pos he)
    obtain ⟨b,hb⟩ := H.returnLimit _ (half_pos he)
    refine ⟨max N (max a b),le_max_left ..,fun n hn => ?_⟩
    obtain ⟨x,y⟩ := max_le_iff.mp ((le_max_right ..).trans hn)
    exact ⟨add_nonneg (ha n x).1 (hb n y).1, by linarith [(ha n x).2,(hb n y).2]⟩
  let p : NumericPlan U := ⟨N,base,H.ready.choose_spec.2,lim⟩
  refine ⟨p,?_⟩
  obtain ⟨a,ha,h⟩ := lim _ (div_pos U.finish.base.gap.1 (by norm_num : (0:ℝ)<6))
  obtain ⟨b,hb⟩ := exists_nat_gt (1/U.finish.base.c₀)
  refine ⟨max a b, ((U.schedule.large.1.trans base).trans ha).trans (le_max_left ..), ?_⟩
  intro n hn
  obtain ⟨x,y⟩ := max_le_iff.mp hn
  refine ⟨ha.trans x, ?_, hb.trans_le (by exact_mod_cast y), ?_⟩
  · rw [NumericPlan.remainder, ite_eq_left (show p.N ≤ n from ha.trans x), abs_of_nonneg (h n x).1]
    exact (h n x).2
  · intro s hs hs'
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [abs_le] at hs' ⊢
    constructor <;> linarith

def chosenPlan (U : P3UpstreamInterface) : NumericPlan U := (scale6 U).val

def activeCoarse (U : P3UpstreamInterface) (n : ℕ) (h : LocalNumeric (chosenPlan U) n) :
    CoarseScale n :=
  U.finish.base.three.coarse rfl n (U.finish.base.large.trans
    (U.schedule.large.2.trans ((chosenPlan U).base.trans h.large)))

theorem coarseBinding (U : P3UpstreamInterface) (n : ℕ) (h : LocalNumeric (chosenPlan U) n) :
    (activeCoarse U n h).C_big = (U.fixed.caps 3).big :=
  (U.finish.base.three.uniformCoarse rfl n _).1

end PermExit1P3
