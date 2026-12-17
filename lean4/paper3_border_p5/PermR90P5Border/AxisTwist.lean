module

public import PermR90P5Border.AxisCubic
public import PermR90P5Border.GraphDifference
public import PermR90P5Border.OrderRestriction

/-! After the common-axis collapse a second, transverse one-parameter subgroup
multiplies every graph entry by the same new parameter. This produces a degree
grading without losing the first family of nonzero normalized differences. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Axis
open Module Finset IsLocalRing Cubic

variable {F L : Type*} [Field F] [Field L] {O : ValuationSubring F} {T : Table F 5 15}
    {swap : Bool} {a : Fin 5}

def transverse (swap : Bool) (a : Fin 5) : (Fin 5 → ℕ) × (Fin 5 → ℕ) :=
  if swap then (fun _ => 0, fun r => if r = a then 0 else 1)
  else (fun r => if r = a then 0 else 1, fun _ => 0)

theorem transverse_weight (swap : Bool) (a r j : Fin 5) :
    cellWeight (transverse swap a).1 (transverse swap a).2 (cell swap r j) =
      if r = a then 0 else 1 := by
  cases swap <;> simp [transverse, cell, cellWeight]

theorem cell_surj (swap : Bool) (u : Cell 5) : ∃ r j, u = cell swap r j := by
  cases swap
  · exact ⟨u.1, u.2, rfl⟩
  · exact ⟨u.2, u.1, rfl⟩

theorem transverse_inside {u : Cell 5} (hu : u ∈ U swap a) :
    cellWeight (transverse swap a).1 (transverse swap a).2 u = 0 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  exact (transverse_weight _ _ _ _).trans (ite_eq_left rfl)

theorem transverse_outside {u : Cell 5} (hu : u ∉ U swap a) :
    cellWeight (transverse swap a).1 (transverse swap a).2 u = 1 := by
  obtain ⟨r,j,rfl⟩ := cell_surj swap u
  rw [transverse_weight, ite_eq_right]
  exact fun h => hu (h.symm ▸ cell_mem swap a j)

variable (p : SlowParameter O (residue O) L) (G : ∀ i, PlaneGraph T O i (U swap a))

abbrev twisted (p : SlowParameter O (residue O) L) (T : Table F 5 15)
    (swap : Bool) (a : Fin 5) :=
  p.twist (transverse swap a).1 (transverse swap a).2 T

theorem scaled_mem (x : O) :
    ∃ y : p.ring, (y : L) = p.incl (x : F) * p.t ∧ residue p.ring y = 0 := by
  obtain ⟨y,hy,hr⟩ := p.ratio x 1 0 (Or.inl (by decide))
  exact ⟨y,by simpa using hy,by simpa using hr⟩

def scaled (x : O) : p.ring := (scaled_mem p x).choose

theorem scaled_apply (x : O) : (scaled p x : L) = p.incl (x : F) * p.t :=
  (scaled_mem p x).choose_spec.1

theorem scaled_zero : scaled p 0 = 0 := by
  apply Subtype.ext
  rw [scaled_apply, show ((0 : O) : F) = 0 from rfl, map_zero, zero_mul]
  rfl

theorem constant_mem (x : O) :
    ∃ y : p.ring, (y : L) = p.incl (x : F) ∧ residue p.ring y = p.res (residue O x) := by
  obtain ⟨y,hy,hr⟩ := p.ratio x 0 0 (Or.inl le_rfl)
  exact ⟨y,by simpa using hy,by simpa using hr⟩

theorem scaled_nonzero {x : O} (hx : x ≠ 0) : scaled p x ≠ 0 := by
  intro he
  have hx' : (x : F) ≠ 0 := fun h => hx (Subtype.ext h)
  have hg := scaled_apply p x
  rw [he] at hg
  exact mul_ne_zero ((map_ne_zero_iff p.incl p.incl.injective).mpr hx') p.ne hg.symm

theorem scaled_basis (i : Fin 15) (u : Cell 5) (hu : u ∈ U swap a) :
    (fun z => (if z = u then 1 else 0) + (scaled p ((G i).X u z) : L)) ∈
    planes (twisted p T swap a) {i} := by
  unfold twisted
  rw [p.planes_twist]
  have h := p.mem_move (cellWeight (transverse swap a).1 (transverse swap a).2) ((G i).basis u hu)
  convert h using 1
  funext z
  rw [SlowParameter.scale]
  by_cases hz : z ∈ U swap a
  · rw [transverse_inside hz, (G i).inside u z hz, scaled_zero]
    split <;> simp
  · have hn : z ≠ u := by rintro rfl; contradiction
    rw [transverse_outside hz, pow_one, ite_eq_right hn, zero_add, ite_eq_right hn, zero_add]
    exact scaled_apply _ _

theorem scaled_graph (i : Fin 15) (v : Cell 5 → L) (hv : v ∈ planes (twisted p T swap a) {i})
    (z : Cell 5) (hz : z ∉ U swap a) :
    v z = ∑ u ∈ U swap a, v u * (scaled p ((G i).X u z) : L) := by
  unfold twisted at hv
  rw [p.planes_twist, SlowParameter.move] at hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,hx,rfl⟩ := hy
    rw [SlowParameter.scale, transverse_outside hz, pow_one, (G i).graph _ hx z hz,
      map_sum, sum_mul]
    apply sum_congr rfl
    intro u hu
    rw [SlowParameter.scale, transverse_inside hu, pow_zero, mul_one, map_mul, scaled_apply, mul_assoc]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, hx, hy, add_mul, sum_add_distrib]
  | smul c x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, hx, mul_sum, mul_assoc]

def twistedGraphs (i : Fin 15) : PlaneGraph (twisted p T swap a) p.ring i (U swap a) where
  X u z := scaled p ((G i).X u z)
  vanish u z := (scaled_mem p _).choose_spec.2
  inside u z hz := by rw [(G i).inside u z hz, scaled_zero]
  outside u z hu := by rw [(G i).outside u z hu, scaled_zero]
  basis := scaled_basis p G i
  graph := scaled_graph p G i

theorem twisted_entries (I : Finset (Fin 15)) (z : Cell 5 × Cell 5) (i : ↥I) :
    (X (twistedGraphs p G) I z i : L) = p.incl (X G I z i) * p.t := scaled_apply _ _

theorem uniform_read {k : Type*} [Field k] {Y : Sieve.Shift k} {S : Sieve.Grid}
    (h : Sieve.Uniform (U swap a) S Y) :
    ∃ r, r ≠ a ∧ ∃ c : k, c ≠ 0 ∧
      ∀ b j, Y (cell swap a j) (cell swap r b) = if b = j then c else 0 := by
  cases swap
  · rcases h with ⟨i,r,c,hir,hc,hu,_,hf⟩ | ⟨i,r,c,hir,hc,hu,_,hf⟩
    · have he : a = i :=
        Sieve.in_stripe.mp (show (a,0) ∈ Sieve.stripe i by rw [← hu]; exact cell_mem false a 0)
      subst i
      refine ⟨r, hir.symm, c, hc, fun b j => ?_⟩
      rw [hf]
      simp [cell]
    · have he (j : Fin 5) : j = i := Sieve.in_stripe.mp (show (j,a) ∈ Sieve.stripe i by
        rw [← hu, Sieve.flip_mem]; exact cell_mem false a j)
      exact (zero_ne_one ((he 0).trans (he 1).symm)).elim
  · rcases h with ⟨i,r,c,hir,hc,hu,_,hf⟩ | ⟨i,r,c,hir,hc,hu,_,hf⟩
    · have he (j : Fin 5) : j = i := Sieve.in_stripe.mp (show (j,a) ∈ Sieve.stripe i by
        rw [← hu]; exact cell_mem true a j)
      exact (zero_ne_one ((he 0).trans (he 1).symm)).elim
    · have he : a = i := Sieve.in_stripe.mp (show (a,0) ∈ Sieve.stripe i by
        rw [← hu, Sieve.flip_mem]; exact cell_mem true a 0)
      subst i
      refine ⟨r,hir.symm,c,hc,fun b j => ?_⟩
      simpa [Sieve.trans,cell] using hf (a,j) (r,b)

theorem twisted_difference {i j : Fin 15} (D : GraphDelta (G i) (G j)) :
    ∃ B : Cell 5 × Cell 5 → p.ring,
      (∀ z, residue p.ring (B z) = p.res (D.red z.1 z.2)) ∧
      ∀ z, (twistedGraphs p G i).X z.1 z.2 - (twistedGraphs p G j).X z.1 z.2 =
        scaled p D.d * B z := by
  choose B hB hr using fun z : Cell 5 × Cell 5 => constant_mem p (D.D z.1 z.2)
  refine ⟨B, hr, fun z => ?_⟩
  apply p.ring.subtype_injective
  rw [map_sub, map_mul]
  change (scaled p ((G i).X z.1 z.2) : L) - (scaled p ((G j).X z.1 z.2) : L) =
    (scaled p D.d : L) * (B z : L)
  have e := congrArg O.subtype (D.factor z.1 z.2)
  rw [map_sub, map_mul] at e
  simp only [ValuationSubring.subtype_apply] at e
  rw [scaled_apply, scaled_apply, scaled_apply, hB, ← sub_mul, ← map_sub, e, map_mul]
  ring

/-- A single arbitrary pair in the batch supplies the uniform tangent after
the transverse twist, even when all graph entries vanish on the special fiber. -/
theorem twisted_tangent
    (hu : ∀ i j, i ≠ j → ∃ D : GraphDelta (G i) (G j), ∃ S, Sieve.Uniform (U swap a) S D.red)
    (I : Finset (Fin 15)) (hi : 2 ≤ I.card) :
    ∃ r, r ≠ a ∧ ∃ (f : Dual (ResidueField p.ring) (Order.Fiber (X (twistedGraphs p G) I)))
      (c : ResidueField p.ring), c ≠ 0 ∧
      (∀ u ∈ Order.rad (X (twistedGraphs p G) I)^2, f u = 0) ∧
      ∀ b j, f (bar (twistedGraphs p G) I j (cell swap r b)) = if b = j then c else 0 := by
  obtain ⟨i,hi',j,hj,hij⟩ := one_lt_card.mp hi
  obtain ⟨D,S,hs⟩ := hu i j hij
  obtain ⟨r,hr,c,hc,hform⟩ := uniform_read hs
  obtain ⟨B,hB,hd⟩ := twisted_difference p G D
  obtain ⟨f,hf,hv⟩ := Order.tangent (X (twistedGraphs p G) I) ⟨i,hi'⟩ ⟨j,hj⟩ (scaled p D.d) B
    (scaled_nonzero p D.nonzero)
    (fun z t => (twistedGraphs p G t.val).vanish z.1 z.2) hd
  refine ⟨r,hr,f,p.res c,(map_ne_zero_iff _ p.res.injective).mpr hc,hv,fun b l => ?_⟩
  rw [bar_other _ _ _ _ _ hr,hf,hB]
  simp only [hform,apply_ite p.res,map_zero]

end PermR90P5Border.Bridge.Axis

